import OrderedComparison
import Compression

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Priority Pack -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}

def level (D : Finset ℝ) (x : ℝ) := (D.filter fun a => a ≤ x).card

theorem level_mono (D : Finset ℝ) : Monotone (level D) :=
  fun _ _ h => card_le_card fun _ w =>
    mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.trans h⟩

theorem strict_level {D : Finset ℝ} {x y : ℝ} (u : y ∈ D) (e : x < y) : level D x < level D y := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (fun _ w => mem_filter.mpr
    ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.trans e.le⟩)).mpr ?_
  exact ⟨y,mem_filter.mpr ⟨u,le_rfl⟩,fun f => e.not_ge (mem_filter.mp f).2⟩

def prefixAt (A : Finset (Finset V × I)) (a : Finset V → ℝ) (T : Finset V) :=
  A.filter fun j => a T ≤ a j.1

theorem Packed.restrict {B : Finset (Finset V × I)} (h : Packed F R L A) (g : B ⊆ A) :
    Packed F R L B where
  mem _ p := h.mem _ (g p)
  cap S := (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ g))).trans (h.cap S)

def credit (F : Family V) (a : Finset V → ℝ) (R L : ℕ) (j : Finset V × I) :=
  (R^L+1)^level (F.image a) (a j.1)

theorem Packed.low_credit [DecidableEq I] (h : Packed F R L A) (a : Finset V → ℝ) (v : T ∈ F) (i : I) :
    ∑ j ∈ A \ prefixAt A a T, credit F a R L j < credit F a R L (T,i) := by
  let f : Finset V × I → ℕ := credit F a R L
  let n := R^L+1
  have w (j : Finset V × I) (e : j ∈ A \ prefixAt A a T) : n*f j ≤ f (T,i) := by
    have d := mem_sdiff.mp e
    have p : a j.1 < a T := lt_of_not_ge fun b => d.2 (mem_filter.mpr ⟨d.1,b⟩)
    have t := strict_level (mem_image_of_mem a v) p
    exact (pow_succ' n _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) t)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  rw [mul_sum]
  refine (sum_le_sum w).trans_lt ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans h.size))
    (by unfold f credit; positivity)

end

/-! ### Saturation -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}

variable [Fintype V]

theorem priority_pack (F : Family V) (a : Finset V → ℝ) (f : Short L F) (R : ℕ) :
    ∃ A : Finset (Labels V R L), Packed F R L A ∧
      ∀ T ∈ F, ∃ S ⊆ T, Tight R L (prefixAt A a T) S := by
  let B := (univ : Finset (Finset (Labels V R L))).filter (Packed F R L)
  have e : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · simp
    simp [fiberSet]
  obtain ⟨A,b,g⟩ := exists_max_image B (fun A => ∑ j ∈ A, credit F a R L j) e
  have h := (mem_filter.mp b).2
  refine ⟨A,h,fun T t => ?_⟩
  by_contra! q
  let P := prefixAt A a T
  have sub : P ⊆ A := filter_subset _ _
  have w := h.restrict sub
  have l : (P.image Prod.snd).card < (univ : Finset (Fin (R^L+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans w.size)
  obtain ⟨i,_,n⟩ := exists_mem_notMem_of_card_lt_card l
  have v : (T,i) ∉ P := fun s => n (mem_image_of_mem Prod.snd s)
  have n := g (insert (T,i) P) (mem_filter.mpr ⟨mem_univ _,w.add f t q i⟩)
  rw [sum_insert v,← sum_sdiff sub] at n
  exact (h.low_credit a t i).not_ge (Nat.le_of_add_le_add_right n)

omit [Fintype V] in
theorem promoted_core (h : Packed F R L A) (r : 0 < R)
    (q : Tight R L (prefixAt A a T) S) :
    Tight R L A S ∧ ∀ j ∈ fiberSet A S, a T ≤ a j.1 := by
  let P := prefixAt A a T
  have l : fiberSet P S ⊆ fiberSet A S := filter_subset_filter _ (filter_subset _ _)
  have u : (fiberSet A S).card ≤ (fiberSet P S).card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos r S.card)
    exact (h.cap S).trans_eq q.symm
  have e := eq_of_subset_of_card_le l u
  change Tight R L P S at q
  unfold Tight at q
  rw [e] at q
  exact ⟨q,fun j v => (mem_filter.mp (mem_filter.mp (e.symm ▸ v : j ∈ fiberSet P S)).1).2⟩

end

/-! ### Promotion -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}

def minimumScore (A : Finset (Finset V × I)) (a : Finset V → ℝ) (S : Finset V) :=
  if h : (fiberSet A S).Nonempty then
    (fiberSet A S).inf' h (fun j => a j.1) else 0

theorem score_in (e : Tight R L A S) (r : 0 < R) (a : Finset V → ℝ) :
    minimumScore A a S ∈ A.image (fun j => a j.1) := by
  rw [minimumScore,dif_pos (e.filled r)]
  obtain ⟨j,h,w⟩ := exists_mem_eq_inf' (e.filled r) (fun j => a j.1)
  exact mem_image.mpr ⟨_,(mem_filter.mp h).1,w.symm⟩

def above (F : Family V) (a : Finset V → ℝ) (t : ℝ) :=
  F.filter fun S => t ≤ a S

theorem score_sprout (e : Tight R L A S) (r : 0 < R) (h : Packed F R L A)
    (l : Short L F) (a : Finset V → ℝ) :
    Sprouts R L (above F a (minimumScore A a S)) S := by
  have u : fiberSet A S ⊆ A := filter_subset _ _
  have w : Packed (above F a (minimumScore A a S)) R L (fiberSet A S) := by
    refine ⟨fun j t => mem_filter.mpr ⟨h.mem _ (u t),?_⟩,(h.restrict u).cap⟩
    rw [minimumScore,dif_pos (e.filled r)]
    exact inf'_le _ t
  have d : Tight R L (fiberSet A S) S := by
    have z : fiberSet (fiberSet A S) S = fiberSet A S := by ext; simp [fiberSet]
    rw [Tight,z]
    exact e
  exact d.sprout r w (fun _ t => l _ (mem_filter.mp t).1)

variable [Fintype V]

theorem promote (r : 0 < R) (a : Finset V → ℝ) :
    ∃ A : Finset (Labels V R L), Packed (band V L) R L A ∧
      ∀ T ∈ band V L, ∃ S ∈ cores R L A, S ⊆ T ∧ a T ≤ minimumScore A a S := by
  obtain ⟨A,h,q⟩ := priority_pack (band V L) a (fun _ l => mem_band.mp l) R
  refine ⟨A,h,fun T t => ?_⟩
  obtain ⟨S,s,u⟩ := q T t
  obtain ⟨e,p⟩ := promoted_core h r u
  refine ⟨_,mem_filter.mpr ⟨mem_band.mpr ((card_le_card s).trans (mem_band.mp t)),e⟩,s,?_⟩
  rw [minimumScore,dif_pos (e.filled r)]
  exact le_inf' _ _ p

end

/-! ### Score Exchange -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}

def scoredEscape (f g : Bit V → ℝ) (p : Duo V) :=
  f (dual p) < g (firstMask p)

variable [Fintype V]

theorem swap_rate (l : LocalValue L g) (f : Bit V → ℝ) (p : Duo V) :
    rho L * flag (f (dual p) < g (dual p)) ≤
      avg (fun t => flag (scoredEscape f g (exchange t p))) := by
  by_cases h : f (dual p) < g (dual p)
  · obtain ⟨T,s,b,w⟩ := l.2 (dual p)
    rw [flag_yes h,mul_one]
    have u : rho T.card = avg (fun t : V → Bool => flag (∀ i ∈ T, t i = needSwap p i)) := by
      rw [prescribed]
      simp [rho]
    refine (rho_antitone s).trans (u.le.trans (avg_mono (fun t => flag_mono ?_)))
    intro i
    rw [scoredEscape,exchange_dual]
    exact h.trans_le (w.symm.trans_le (l.1 (mark_le.mpr (exchange_holds b i))))
  rw [flag_no h,mul_zero]
  exact avg_nn fun _ => flag_nn _

theorem swap_avg (l : LocalValue L g) (f : Bit V → ℝ) :
    rho L * prob (fun p => f (dual p) < g (dual p)) ≤ prob (scoredEscape f g) := by
  rw [prob,← avg_mul]
  refine (avg_mono (swap_rate l f)).trans_eq ?_
  rw [avg_swap (fun p t => flag (scoredEscape f g (exchange t p)))]
  have u (t : V → Bool) :
      avg (fun p => flag (scoredEscape f g (exchange t p))) = prob (scoredEscape f g) :=
    avg_iso (Equiv.mk _ _ (exchange_twice t) (exchange_twice t)) _ _ (fun _ => rfl)
  simp only [u,avg_const]

theorem product_scores (l : Monotone f) (g : Short L G) (e : ∅ ∈ G)
    (h : ∀ S ∈ G, Sprouts R L (above (band V L) (fun T => f (mark T)) (a S)) S)
    (p : 0 < L) (r : 2^35*L ≤ R) :
    prob (fun q => f (dual q) < peak G a (dual q)) ≤ rho (600*L) := by
  apply le_of_mul_le_mul_left _ (rho_pos L)
  rw [← rho_add]
  refine (swap_avg (peak_local e _ g) f).trans ((le_trans ?_ (rho_antitone
    (show L+600*L ≤ 648*L by omega))))
  rw [prob,twin_avg]
  apply avg_upper
  intro y
  obtain ⟨S,s,u,w⟩ := attain e a (mask 0 y)
  refine (avg_mono fun z => flag_mono ?_).trans ((h S s).hit p r u)
  rintro d ⟨T,t,b⟩
  change f (dual (twin y z)) < peak G a (mask 0 y) at d
  exact d.not_ge (w.symm.trans_le ((mem_filter.mp t).2.trans (l b)))

end

/-! ### Score Compare -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}
variable [Fintype V] [Fintype X] [Nonempty X] {x : X → Bit V}

theorem score_compare (o : Orthogonal (band V (64*L)) (signs x))
    (p : 0 < L) (l : LocalValue L f) (u : LocalValue L g)
    {D : Finset ℝ} {m : ℕ} (d : ∀ z, g z ∈ D) (small : D.card < 2^m)
    (b : m+1 ≤ 2^(100*L))
    (q : prob (fun i => f (dual i) < g (dual i)) ≤ rho (600*L)) :
    prob (fun i => f (x i) < g (x i)) ≤ rho (20*L) := by
  have frame : Frame x (@dual V) L := ⟨o,rare_orthogonal _⟩
  let a z := level D (g z)
  have h z : a z < 2^m := (card_filter_le _ _).trans_lt small
  choose C lc hc vc using (fun i => u.2 (x i))
  choose W lw hw vw using (fun j => l.2 (dual j))
  refine frame.ordered lc lw (fun i => a (x i)) (fun j => a (dual j))
    (fun i _ => hc i) hw (fun i => h _) (fun j => h _) ?_ ?_ b p q
  · intro i j _ _ t m
    exact t.not_ge (level_mono D ((vc i).symm.trans_le (u.1 m)))
  intro i j gain nz t m
  have e : g (x i) ≤ g (dual j) := le_of_not_gt (fun s => t.not_gt (strict_level (d _) s))
  exact gain.not_ge (e.trans ((le_of_not_gt nz).trans ((vw j).symm.trans_le (l.1 m))))

theorem level_budget (R L : ℕ) (r : R ≤ 2^36*L) (p : 0 < L) :
    R^L < 2^((R+1)*L) ∧ (R+1)*L+1 ≤ 2^(100*L) := by
  constructor
  · rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) p.ne'
  have a : R+1 ≤ 2^37*2^L := by
    have e := Nat.lt_two_pow_self (n:=L)
    omega
  have t := Nat.mul_le_mul a (Nat.lt_two_pow_self (n:=L)).le
  rw [← pow_add,← pow_add] at t
  exact t.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end

/-! ### Extensions -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}

def attainedAt (D k : ℕ) (f : Bit V → ℝ) (S : Finset V) :=
  (band V k).filter fun T =>
    Sprouts D k (above (band V k) (fun W => f (mark W)) (f (mark T))) S

theorem at_zero (D k : ℕ) (f : Bit V → ℝ) (S : Finset V) :
    (attainedAt D k f S).Nonempty := by
  have m : (∅ : Finset V) ∈ band V k := mem_band.mpr (by simp)
  refine ⟨_,mem_filter.mpr ⟨m,Unit,univ,fun _ => ∅,univ_nonempty,?_,by simp,?_⟩⟩
  · intro W
    by_cases e : W = ∅
    · simp [e]
    simp [e]
  exact fun _ _ => ⟨_,mem_filter.mpr ⟨m,le_rfl⟩,empty_subset _⟩

def stretch (D k : ℕ) (f : Bit V → ℝ) (S : Finset V) :=
  (attainedAt D k f S).sup' (at_zero _ _ _ _) (fun T => f (mark T))

theorem stretch_witness (D k : ℕ) (f : Bit V → ℝ) (S : Finset V) :
    Sprouts D k (above (band V k) (fun W => f (mark W)) (stretch D k f S)) S := by
  obtain ⟨T,t,e⟩ := exists_mem_eq_sup' (at_zero D k f S) (fun T => f (mark T))
  rw [stretch,e]
  exact (mem_filter.mp t).2

theorem stretch_mono (D k : ℕ) (f : Bit V → ℝ) (u : U ⊆ S) :
    stretch D k f U ≤ stretch D k f S := by
  apply Finset.sup'_le
  intro T t
  obtain ⟨m,I,A,W,n,l,b,c⟩ := mem_filter.mp t
  refine le_sup' (fun T => f (mark T)) (s:=attainedAt D k f S)
    (b:=T) (mem_filter.mpr ⟨m,I,A,W,n,l,b,?_⟩)
  intro i a
  obtain ⟨T,r,v⟩ := c i a
  exact ⟨_,r,v.trans (union_subset_union u Subset.rfl)⟩

end

/-! ### Small Image -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}
variable [Fintype X] [Nonempty X] [Fintype Y]

omit [Nonempty X] in
theorem Test.half_orth (p : Test x y R k) :
    Orthogonal (band V (64*k)) (signs x) := by
  have u : band V (64*k) ⊆ band V (64*(2*k)) := by
    intro S a
    exact mem_band.mpr ((mem_band.mp a).trans (by omega))
  exact ⟨fun _ a => p.orth.diag _ (u a),
    fun _ a _ b => p.orth.zero _ (u a) _ (u b)⟩

def raised (k : ℕ) (f : Bit V → ℝ) :=
  peak (band V k) (stretch (2^35*k) k f)

theorem Test.raise_cost (p : Test x y R k) (l : LocalValue k f)
    {D : Finset ℝ} (d : ∀ z, f z ∈ D) (b : D.card ≤ (2^35*k)^k) :
    prob (fun i => f (x i) < raised k f (x i)) ≤ rho (20*k) := by
  have w : 0 < k := by have := p.pos; omega
  have r := level_budget (2^35*k) k (by omega) w
  have e : (∅ : Finset V) ∈ band V k := mem_band.mpr (by simp)
  have u : Short k (band V k) := fun _ v => mem_band.mp v
  refine score_compare p.half_orth w l (peak_local e _ u) (D:=D) ?_ (b.trans_lt r.1) r.2
    (product_scores l.1 u e (fun _ _ => stretch_witness _ _ _ _) w le_rfl)
  intro z
  obtain ⟨S,_,_,s⟩ := attain e (stretch (2^35*k) k f) z
  obtain ⟨T,_,t⟩ := exists_mem_eq_sup' (at_zero (2^35*k) k f S) (fun T => f (mark T))
  rw [raised,← s,stretch,t]
  exact d _

theorem Test.small_image (p : Test x y R k) (l : LocalValue k f) :
    ∃ j, LocalValue k j ∧ (∀ z, f z ≤ j z) ∧
      prob (fun i => f (x i) < j (x i)) ≤ rho (20*k) ∧
      prob (fun i => j (x i) < raised k j (x i)) ≤ rho (20*k) := by
  let M := 2^35*k
  have w : 0 < k := by have := p.pos; omega
  have n : 0 < M := by unfold M; positivity
  let a (T : Finset V) := f (mark T)
  obtain ⟨A,h,q⟩ := promote (L:=k) n a
  let F := cores M k A
  let b := minimumScore A a
  have e : ∅ ∈ F := by
    obtain ⟨S,s,u,_⟩ := q ∅ (mem_band.mpr (by simp))
    rwa [subset_empty.mp u] at s
  have hi z : f z ≤ peak F b z := by
    obtain ⟨T,u,c,r⟩ := l.2 z
    obtain ⟨S,s,d,m⟩ := q T (mem_band.mpr u)
    exact r.symm.trans_le (m.trans (peak_le e _ s (c.sub d)))
  have j : Short k (band V k) := fun _ i => mem_band.mp i
  have d z : peak F b z ∈ A.image (fun i => a i.1) := by
    obtain ⟨S,s,_,r⟩ := attain e b z
    rw [← r]
    exact score_in (mem_filter.mp s).2 n a
  have r := level_budget M k (by unfold M; omega) w
  have loss := product_scores (a:=b) l.1 cores_short e
    (fun _ u => score_sprout (mem_filter.mp u).2 n h j a) w le_rfl
  have v := peak_local e b cores_short
  exact ⟨_,v,hi,score_compare p.half_orth w l v d
    ((card_image_le.trans h.size).trans_lt r.1) r.2 loss,
    p.raise_cost v d (card_image_le.trans h.size)⟩

end

end MonotoneClique

#print axioms MonotoneClique.level_mono
#print axioms MonotoneClique.strict_level
#print axioms MonotoneClique.Packed.restrict
#print axioms MonotoneClique.Packed.low_credit
#print axioms MonotoneClique.priority_pack
#print axioms MonotoneClique.promoted_core
#print axioms MonotoneClique.score_in
#print axioms MonotoneClique.score_sprout
#print axioms MonotoneClique.promote
#print axioms MonotoneClique.swap_rate
#print axioms MonotoneClique.swap_avg
#print axioms MonotoneClique.product_scores
#print axioms MonotoneClique.score_compare
#print axioms MonotoneClique.level_budget
#print axioms MonotoneClique.at_zero
#print axioms MonotoneClique.stretch_witness
#print axioms MonotoneClique.stretch_mono
#print axioms MonotoneClique.Test.half_orth
#print axioms MonotoneClique.Test.raise_cost
#print axioms MonotoneClique.Test.small_image
