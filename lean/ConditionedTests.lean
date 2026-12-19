import Conditioning
import Compression

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Growth -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}

def forceRate (k : ℕ) := 2^60*k

structure Window (x : X → Bit V) (y : Y → Bit V) (k : ℕ) : Prop where
  test : Test x y (forceRate k) (2*k)
  start : 2 ≤ k

omit [Nonempty X] [Nonempty Y] in
theorem Window.orth (p : Window x y k) :
    Orthogonal (band V (64*(2*k))) (signs x) := by
  have d : band V (64*(2*k)) ⊆ band V (64*(2*(2*k))) :=
    fun _ h => mem_band.mpr ((mem_band.mp h).trans (by omega))
  exact ⟨fun _ h => p.test.orth.diag _ (d h),
    fun _ h _ t => p.test.orth.zero _ (d h) _ (d t)⟩

def massAt (k : ℕ) (U : Finset V) (B : Finset Y) :=
  (forceRate k:ℝ)^U.card * B.card

end

/-! ### Growth Cost -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}
variable (p : Window x y k)

include p

omit [Nonempty X] in
theorem Window.sparse_bound (b : U.card ≤ 4*k) (g : ∀ j ∈ B, holds (y j) U) :
    massAt k U B ≤ 3*rho (24*U.card)*Fintype.card Y := by
  have l : B ⊆ univ.filter (fun j => holds (y j) U) := fun j h =>
    mem_filter.mpr ⟨mem_univ _,g j h⟩
  have h := p.test.spread U (by omega)
  rw [avg,count_flags,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card l))
    (by positivity)).trans h

end

/-! ### Reserve -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}
def focus (y : Y → Bit V) (B : Finset Y) (T : Finset V) :=
  B.filter fun j => holds (y j) T

def Full (y : Y → Bit V) (k : ℕ) (U : Finset V) (B : Finset Y) :=
  ∀ S : Finset V, Disjoint S U → S.card ≤ 2*k →
    (forceRate k:ℝ)^S.card * (focus y B S).card ≤ B.card

end

/-! ### Fresh -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}

def fresh (y : Y → Bit V) (B : Finset Y) (U : Finset V) (i : ↥B) : Bit V :=
  fun v => y i.val v ∧ v ∉ U

def strip (U : Finset V) (F : Family V) := F.image fun S => S \ U

omit [Fintype V] in
theorem Short.strip (l : Short k F) : Short k (MonotoneClique.strip U F) := by
  intro T t
  obtain ⟨S,s,rfl⟩ := mem_image.mp t
  exact (card_le_card sdiff_subset).trans (l _ s)

omit [Fintype V] [Fintype Y] [Nonempty Y] in
theorem strip_up {j : ↥B} (h : seen F (y j.val)) :
    seen (strip U F) (fresh y B U j) := by
  obtain ⟨T,t,v⟩ := h
  exact ⟨_,mem_image_of_mem _ t,fun i w =>
    ⟨v i (mem_sdiff.mp w).1,(mem_sdiff.mp w).2⟩⟩

omit [Fintype V] in
theorem strip_down {z : Bit V} (a : holds z U) (h : seen (strip U F) z) : seen F z := by
  obtain ⟨T,t,v⟩ := h
  obtain ⟨S,s,rfl⟩ := mem_image.mp t
  refine ⟨_,s,fun i e => ?_⟩
  by_cases u : i ∈ U
  · exact a i u
  exact v i (mem_sdiff.mpr ⟨e,u⟩)

end

/-! ### Dense Port -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}

omit [Fintype V] [Fintype Y] [Nonempty Y] in
theorem dense_core {Z : Y → Finset V} (D : ℕ) (n : B.Nonempty) (l : ∀ i ∈ B, (Z i).card ≤ k)
    (d : ∀ i ∈ B, Disjoint (Z i) U) :
    ∃ S : Finset V, ∃ J : Finset Y, J.Nonempty ∧ J ⊆ B ∧
      Disjoint S U ∧ S.card ≤ k ∧ (∀ i ∈ J, S ⊆ Z i) ∧ B.card ≤ D^S.card*J.card ∧
        Spread D J (fun i => Z i \ S) := by
  let W (T : Finset V) := B.filter fun i => T ⊆ Z i
  let f (T : Finset V) := D^T.card * (W T).card
  let H := B.biUnion fun i => (Z i).powerset
  obtain ⟨i,h⟩ := n
  have e : ∅ ∈ H := mem_biUnion.mpr ⟨i,h,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨S,t,m⟩ := exists_max_image H f ⟨_,e⟩
  have c : B.card ≤ f S := by simpa [f,W] using (m _ e)
  obtain ⟨j,b,o⟩ := mem_biUnion.mp t
  have v : S ⊆ Z j := mem_powerset.mp o
  refine ⟨S,W S,⟨j,mem_filter.mpr ⟨b,v⟩⟩,filter_subset _ _,Disjoint.mono_left v (d _ b),
    (card_le_card v).trans (l _ b),fun _ j => (mem_filter.mp j).2,c,?_⟩
  intro T
  let A := (W S).filter fun i => T ⊆ Z i \ S
  by_cases q : A.Nonempty
  case neg =>
    change D^T.card*A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp q]
  have inc : A ⊆ W (S ∪ T) := by
    intro i r
    obtain ⟨u,a⟩ := mem_filter.mp r
    obtain ⟨w,g⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨w,union_subset g (Subset.trans a sdiff_subset)⟩
  obtain ⟨i,a⟩ := q
  obtain ⟨w,t⟩ := mem_filter.mp (inc a)
  have z := m _ (mem_biUnion.mpr ⟨i,w,mem_powerset.mpr t⟩)
  have p : 0 < D^S.card := Nat.pos_of_ne_zero (by
    intro e
    unfold f at c
    rw [e,zero_mul] at c
    have := card_pos.mpr (show B.Nonempty from ⟨_,b⟩)
    omega)
  apply Nat.le_of_mul_le_mul_left _ p
  have ds : Disjoint T S := Disjoint.mono_left (mem_filter.mp a).2 sdiff_disjoint
  unfold f at z
  rw [card_union_of_disjoint ds.symm,pow_add,mul_assoc] at z
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card inc))).trans z

end

/-! ### Positive Law -/

section
def common {V : Type} (D : Finset (Family V)) (x : Bit V) := ∀ F ∈ D, seen F x

end

/-! ### Reverse Mass -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] {L w R : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {P : X → Prop} {Q : Y → Prop}
    {A : Finset I} {W : I → Finset V}
variable [Nonempty X] [Nonempty Y]


omit [Nonempty Y] in
theorem Frame.receive (o : Frame x y L) (Q : Y → Prop) :
    avg (mass x y (fun _ => ∅) (fun _ => True) Q L) = prob Q := by
  rw [full_weight (fun _ => ∅),MonotoneClique.weighted,avg_kernel]
  have e : (∅ : Finset V) ∈ band V (64*L) := by simp
  rw [sum_eq_single_of_mem _ e]
  · unfold masked signs rare prob
    simp [unitFactor,boost,scale,rho]
  intro S s h
  have u := o.left.zero S s _ e h
  simp only [dot,show signs x ∅ = fun _ => 1 by ext; simp [signs],mul_one] at u
  unfold masked
  simp [unitFactor,u,boost]

end

/-! ### Common -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r a h : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}
    {D L : Finset (Family V)}

variable [Fintype Y] [Nonempty Y] {q : Y → Bit V}


theorem Frame.split_fail (o : Frame x q k) (Q : Y → Prop) (P : X → Prop)
    (D : Finset (Family V)) (z : ∀ F ∈ D, Short k F)
    (l : ∀ i, Q i → common D (q i)) :
    avg (mass x q (fun _ => ∅) P Q k) ≤
      avg (mass x q (fun _ => ∅) (fun i => P i ∧ common D (x i)) Q k) +
        D.card * rho (291*k) := by
  induction D using Finset.induction_on generalizing P with
  | empty => simp [common]
  | @insert F D e ih =>
    let A i := P i ∧ seen F (x i)
    let B i := P i ∧ ¬seen F (x i)
    have b : avg (mass x q (fun _ => ∅) B Q k) ≤ rho (291*k) := by
      refine o.missingRight (W:=fun j => pick F (q j)) (by simp)
        (fun j => (z F (mem_insert_self _ _)).picked _) (by simp [holds])
        (fun _ _ => pick_held _ _) ?_
      exact fun i j d t h => d.2 ⟨_,pick_mem (l j t F (mem_insert_self _ _)),h⟩
    have a := ih A (fun f d => z _ (mem_insert_of_mem d))
      (fun j t f d => l j t f (mem_insert_of_mem d))
    have f : (fun i => A i ∧ common D (x i)) =
        (fun i => P i ∧ common (insert F D) (x i)) := by
      ext; simp [common,A,and_assoc]
    rw [f] at a
    have c : mass x q (fun _ => ∅) P Q k =
        fun i => mass x q (fun _ => ∅) A Q k i + mass x q (fun _ => ∅) B Q k i := by
      funext i
      by_cases w : seen F (x i.1) <;> simp [A,B,mass,summand,masked,w]
    rw [c,avg_add,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact add_le_add a b

end

/-! ### Mask Credit -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {W : Y → Finset V}

def soft (w : ℕ) (F : Family V) (S : Finset V) :=
  ∀ a : Wash V, holds (mask 0 a) S →
    avg (fun b => flag (¬seen F (dual (twin a b)))) ≤ rho (8*w)

theorem soft_sprouts (s : Sprouts (2^32*w) k F S)
    (p : 0 < w) (r : k < 2^w) : soft w F S := by
  intro a h
  obtain ⟨I,A,W,n,sp,l,sub⟩ := s
  refine le_trans (avg_mono ?_) (log_hit sp n (fun i b => (l i b).trans_lt r) p le_rfl)
  intro z
  apply flag_mono
  rintro m ⟨i,u,g⟩
  obtain ⟨T,v,b⟩ := sub i u
  apply m
  refine ⟨_,v,fun j t => ?_⟩
  rcases mem_union.mp (b t) with e|e
  · exact twin_left a z j (h _ e)
  exact twin_right a z j (g _ e)

end

/-! ### Helpful -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {W : Y → Finset V}

def helpful (w : ℕ) (F : Family V) := univ.filter (fun i => soft w F {i})

end

/-! ### Hot Core -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V}

theorem bits_sq (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        rw [pow_succ 2 (n+1+1)]
        linarith [Nat.zero_le n,Nat.zero_le (n^2)]

def bitsFor (k : ℕ) := Nat.log 2 k + 1

theorem force_bits (p : 0 < k) : k*(2^32*bitsFor k)^2 ≤ (forceRate k)^2 := by
  have u : bitsFor k ^ 2 ≤ 4*k := (bits_sq _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ p.ne'))
  unfold forceRate
  rw [mul_pow]
  exact (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ u)).trans
    (by linarith [Nat.zero_le (k^2)])

theorem soft_core (p : 0 < k) (u : Full y k U B) (a : A ⊆ B) (b : A.Nonempty)
    (w : Short k F) (l : ∀ j ∈ A, seen F (fun v => y j v ∧ v ∉ U)) :
    ∃ S, soft (bitsFor k) F S ∧ Disjoint S U ∧
      (∃ j ∈ A, holds (y j) S) ∧
      k^S.card * A.card^2 ≤ B.card^2 := by
  let W := fun j => pick F (fun v => y j v ∧ v ∉ U)
  have t (j) : holds (fun v => y j v ∧ v ∉ U) (W j) := pick_held _ _
  obtain ⟨S,J,g,v,r,f,h,m,e⟩ :=
    dense_core (Z:=W) (U:=U) (k:=k) (2^32*bitsFor k) b
      (fun _ _ => w.picked _)
      (fun j _ => disjoint_left.mpr fun i d q => (t j i d).2 q)
  have d : Sprouts (2^32*bitsFor k) k F S := by
    refine ⟨Y,J,_,g,e,fun j _ => (card_le_card sdiff_subset).trans (w.picked _),?_⟩
    intro j q
    refine ⟨W j,pick_mem (l j (v q)),?_⟩
    exact fun i c => mem_union.mpr (or_iff_not_imp_left.mpr (fun n => mem_sdiff.mpr ⟨c,n⟩))
  have i : J ⊆ focus y B S := fun j q =>
    mem_filter.mpr ⟨a (v q),fun z m => (t j z (h _ q m)).1⟩
  obtain ⟨j,z⟩ := g
  refine ⟨S,soft_sprouts d (Nat.succ_pos _) (Nat.lt_pow_succ_log_self (by decide) _),r,
    ⟨j,v z,(mem_filter.mp (i z)).2⟩,?_⟩
  have z1 : forceRate k ^ S.card * J.card ≤ B.card :=
    (Nat.mul_le_mul_left _ (card_le_card i)).trans (by exact_mod_cast u S r (by omega))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 2)
    _ = (k*(2^32*bitsFor k)^2)^S.card * J.card^2 := by
      rw [mul_pow _ J.card,mul_pow k,mul_assoc,← pow_mul,← pow_mul,mul_comm 2 S.card]
    _ ≤ ((forceRate k)^2)^S.card * J.card^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (force_bits p) _)
    _ = (forceRate k ^ S.card * J.card)^2 := by rw [← pow_mul,mul_comm 2 S.card,pow_mul,← mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left z1 2

end

/-! ### Port Mass -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V}

theorem small_core (p : 2 ≤ k) (u : Full y k U B) (a : A ⊆ B) (w : Short k F)
    (l : ∀ j ∈ A, seen F (fun v => y j v ∧ v ∉ U))
    (e : ¬soft (bitsFor k) F ∅)
    (d : ∀ j ∈ A, ∀ i ∈ helpful (bitsFor k) F, i ∉ U → ¬y j i) :
    k*A.card ≤ B.card := by
  by_cases b : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp b]
  obtain ⟨S,s,o,⟨j,h,v⟩,t⟩ := soft_core (by omega) u a b w l
  have q : 2 ≤ S.card := by
    by_contra! c
    rcases Nat.eq_zero_or_pos S.card with z|z
    · exact e (card_eq_zero.mp z ▸ s)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
    exact d _ h i (mem_filter.mpr ⟨mem_univ i,s⟩) (disjoint_left.mp o (mem_singleton_self _)) (v i (mem_singleton_self i))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) q)).trans t

end

end MonotoneClique

#print axioms MonotoneClique.Window.orth
#print axioms MonotoneClique.Window.sparse_bound
#print axioms MonotoneClique.Short.strip
#print axioms MonotoneClique.strip_up
#print axioms MonotoneClique.strip_down
#print axioms MonotoneClique.dense_core
#print axioms MonotoneClique.Frame.receive
#print axioms MonotoneClique.Frame.split_fail
#print axioms MonotoneClique.soft_sprouts
#print axioms MonotoneClique.bits_sq
#print axioms MonotoneClique.force_bits
#print axioms MonotoneClique.soft_core
#print axioms MonotoneClique.small_core
