import Transfer
import Model

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Packing -/

section
variable {V I : Type} {S T : Finset V} {F G : Family V}
    {L R : ℕ} {A : Finset (Finset V × I)}

def fiberSet (A : Finset (Finset V × I)) (T : Finset V) := A.filter fun a => T ⊆ a.1

structure Packed (F : Family V) (R L : ℕ) (A : Finset (Finset V × I)) : Prop where
  mem : ∀ a ∈ A, a.1 ∈ F
  cap : ∀ S, R^S.card * (fiberSet A S).card ≤ R^L

def Tight (R L : ℕ) (A : Finset (Finset V × I)) (S : Finset V) :=
  R^S.card * (fiberSet A S).card = R^L

theorem Packed.size (h : Packed F R L A) : A.card ≤ R^L := by
  simpa [fiberSet] using h.cap ∅

theorem Packed.add [DecidableEq I] (h : Packed F R L A) (f : Short L F)
    (t : T ∈ F) (loose : ∀ S ⊆ T, ¬Tight R L A S) (i : I) :
    Packed F R L (insert (T,i) A) where
  mem a l := by
    rcases mem_insert.mp l with rfl|m
    · exact t
    exact h.mem _ m
  cap S := by
    by_cases e : S ⊆ T
    · have w : S.card ≤ L := (card_le_card e).trans (f T t)
      have q : R^S.card * (fiberSet A S).card < R^L := lt_of_le_of_ne (h.cap S) (loose S e)
      have r : R^L = R^S.card * R^(L-S.card) := by rw [← pow_add,Nat.add_sub_of_le w]
      rw [r] at q ⊢
      have n : (fiberSet A S).card < R^(L-S.card) :=
        lt_of_mul_lt_mul_left q (Nat.zero_le _)
      have l : fiberSet (insert (T,i) A) S = insert (T,i) (fiberSet A S) := by
        simp [fiberSet,filter_insert,e]
      rw [l]
      exact Nat.mul_le_mul_left _ ((card_insert_le _ _).trans n)
    have w : fiberSet (insert (T,i) A) S = fiberSet A S := by simp [fiberSet,filter_insert,e]
    rw [w]
    exact h.cap S

abbrev Labels (V : Type) (R L : ℕ) := Finset V × Fin (R^L+1)

theorem packed_max [Fintype V] (f : Short L F) :
    ∃ A : Finset (Labels V R L), Packed F R L A ∧
      ∀ T ∈ F, ∃ S ⊆ T, Tight R L A S := by
  let B := (univ : Finset (Finset (Labels V R L))).filter (Packed F R L)
  have e : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · simp
    simp [fiberSet]
  obtain ⟨A,a,g⟩ := exists_max_image B Finset.card e
  have h := (mem_filter.mp a).2
  refine ⟨A,h,fun T t => ?_⟩
  by_contra! q
  have l : (A.image Prod.snd).card < (univ : Finset (Fin (R^L+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans h.size)
  obtain ⟨i,_,n⟩ := exists_mem_notMem_of_card_lt_card l
  have v : (T,i) ∉ A := fun s => n (mem_image_of_mem Prod.snd s)
  have w := g (insert (T,i) A) (mem_filter.mpr ⟨mem_univ _,h.add f t q i⟩)
  rw [card_insert_of_notMem v] at w
  omega

end

/-! ### Cores -/

section
variable {V I : Type} {S T : Finset V} {F G : Family V}
    {L R : ℕ} {A : Finset (Finset V × I)}

theorem Tight.filled (e : Tight R L A T) (r : 0 < R) : (fiberSet A T).Nonempty := by
  have h : 0 < R^T.card * (fiberSet A T).card := e.symm ▸ (pow_pos r L)
  exact card_pos.mp (Nat.pos_of_mul_pos_left h)

theorem Tight.sprout (e : Tight R L A T) (r : 0 < R) (h : Packed F R L A) (f : Short L F) :
    Sprouts R L F T := by
  let W (a : Finset V × I) := a.1 \ T
  have incl (a : Finset V × I) (u : a ∈ fiberSet A T) := h.mem _ (mem_filter.mp u).1
  refine ⟨_,fiberSet A T,W,e.filled r,?_,fun a u =>
    (card_le_card sdiff_subset).trans (f _ (incl a u)),fun a u => ⟨_,incl a u,?_⟩⟩
  · intro S
    let B := (fiberSet A T).filter fun a => S ⊆ W a
    by_cases z : B.Nonempty
    · obtain ⟨b,hb⟩ := z
      have d : Disjoint T S := disjoint_left.mpr fun i m l =>
        (mem_sdiff.mp ((mem_filter.mp hb).2 l)).2 m
      have q : B ⊆ fiberSet A (T ∪ S) := by
        intro a ha
        obtain ⟨u,v⟩ := mem_filter.mp ha
        obtain ⟨w,y⟩ := mem_filter.mp u
        exact mem_filter.mpr ⟨w,union_subset y (Subset.trans v sdiff_subset)⟩
      have g := (Nat.mul_le_mul_left _ (card_le_card q)).trans (h.cap (T ∪ S))
      rw [card_union_of_disjoint d,pow_add,mul_assoc,← show _ = R^L from e] at g
      exact Nat.le_of_mul_le_mul_left g (pow_pos r _)
    change R^S.card * B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp z,card_empty,mul_zero]
    exact Nat.zero_le _
  intro i u
  by_cases v : i ∈ T
  · exact mem_union_left _ v
  exact mem_union_right _ (mem_sdiff.mpr ⟨u,v⟩)

variable [Fintype V]

def cores (R L : ℕ) (A : Finset (Finset V × I)) := (band V L).filter (Tight R L A)

theorem cores_short : Short L (cores R L A) :=
  fun _ h => mem_band.mp (mem_filter.mp h).1

theorem pack_cores (f : Short L F) (R : ℕ) :
    ∃ A : Finset (Labels V R L), Packed F R L A ∧
      ∀ x, seen F x → seen (cores R L A) x := by
  obtain ⟨A,h,g⟩ := packed_max (R:=R) f
  refine ⟨A,h,fun x e => ?_⟩
  obtain ⟨T,t,w⟩ := e
  obtain ⟨S,s,v⟩ := g T t
  exact ⟨_,mem_filter.mpr ⟨mem_band.mpr ((card_le_card s).trans (f T t)),v⟩,w.sub s⟩

theorem core_extra {X : Type} [Fintype X] [Nonempty X] {x : X → Bit V}
    (o : Orthogonal (band V (64*L)) (signs x)) (f : Short L F) (h : Packed F R L A)
    (p : 0 < L) (r : 2^35 * L ≤ R) :
    avg (fun v => flag (extra (cores R L A) F (x v))) ≤ rho (20*L) :=
  comparison o f cores_short
    (fun _ u => (mem_filter.mp u).2.sprout (by omega) h f) p r

end

/-! ### Incidence -/

section
variable {V I : Type} {S T : Finset V} {F G : Family V}
    {L R : ℕ} {A : Finset (Finset V × I)}

theorem Packed.incidence (h : Packed F R L A) (f : Short L F) (G : Family V) :
    ∑ S ∈ G, (fiberSet A S).card ≤ 2^L * R^L := by
  have w (a : Finset V × I) (ha : a ∈ A) :
      (∑ S ∈ G, if S ⊆ a.1 then 1 else 0) ≤ (2:ℕ)^L := by
    have b : (G.filter fun S => S ⊆ a.1) ⊆ a.1.powerset :=
      fun _ u => mem_powerset.mpr (mem_filter.mp u).2
    rw [← card_filter]
    refine (card_le_card b).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (f _ (h.mem a ha))
  simp only [fiberSet,card_filter]
  rw [sum_comm]
  refine (sum_le_sum w).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ h.size

def Sparse (R L : ℕ) {Y : Type} [Fintype Y] (y : Y → Bit V) :=
  ∀ S : Finset V, S.card ≤ L →
    (R:ℝ)^S.card * avg (fun v => flag (holds (y v) S)) ≤ 3 * rho (24*S.card)

variable {Y : Type} [Fintype Y] {y : Y → Bit V} {k : ℕ}

theorem Sparse.core (q : Sparse R L y) (l : S.card ≤ L) (b : k ≤ S.card)
    (e : Tight R L A S) :
    (R:ℝ)^L * avg (fun v => flag (holds (y v) S)) ≤
      3 * rho (24*k) * (fiberSet A S).card := by
  have a : (R:ℝ)^L = (R:ℝ)^S.card * (fiberSet A S).card := by
    exact_mod_cast (show _ = R^L from e).symm
  rw [a,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((q S l).trans
    (mul_le_mul_of_nonneg_left (rho_antitone (by omega)) (by norm_num))) (by positivity)

def cutWidth (k : ℕ) (G : Family V) := G.filter fun S => S.card < k

theorem cut_short : Short k (cutWidth k G) := fun _ h => (mem_filter.mp h).2.le

theorem cut_seen {z : Bit V} (h : seen (cutWidth k G) z) : seen G z := by
  obtain ⟨S,a,b⟩ := h
  exact ⟨_,(mem_filter.mp a).1,b⟩

theorem cut_extra {z : Bit V} (h : extra G (cutWidth k G) z) :
    seen (G.filter fun S => k ≤ S.card) z := by
  obtain ⟨⟨S,a,b⟩,n⟩ := h
  exact ⟨_,mem_filter.mpr ⟨a,le_of_not_gt fun t => n ⟨_,mem_filter.mpr ⟨a,t⟩,b⟩⟩,b⟩

end

/-! ### Compress -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {G F : Family V} {R k s t : ℕ}
    {A : Pool (Bit V)} {f g : Bit (Bit V)}

theorem cut_rate (p : 0 < k) : 3 * rho (24*k) * (2:ℝ)^(2*k) ≤ rho (4*k) := by
  rw [show 24*k = 2*k + (18*k + 4*k) by omega,rho_add,rho_add]
  have a := rho_cancel (2*k)
  have b : 3 * rho (18*k) ≤ 1 := by
    have h : rho (18*k) ≤ rho 2 := rho_antitone (by omega)
    norm_num [rho] at h ⊢
    linarith
  calc
    _ = 2^(2*k) * rho (2*k) * ((3 * rho (18*k)) * rho (4*k)) := by ring
    _ ≤ _ := by rw [a,one_mul]; exact mul_le_of_le_one_left (rho_pos _).le b

theorem drop_cost {I : Type} {B : Finset (Finset V × I)}
    (q : Sparse R (2*k) y) (f : Short (2*k) F) (h : Packed F R (2*k) B)
    (r : 0 < R) (p : 0 < k) :
    let G := cores R (2*k) B
    avg (fun v => flag (extra G (cutWidth k G) (y v))) ≤ rho (4*k) := by
  intro G
  let J := G.filter fun S => k ≤ S.card
  have n : 0 < (R:ℝ)^(2*k) := by positivity
  refine (avg_mono (fun v => flag_mono cut_extra)).trans ?_
  refine (avg_union J (fun v S => holds (y v) S)).trans ?_
  apply le_of_mul_le_mul_left _ n
  rw [mul_sum]
  have a (S : Finset V) (u : S ∈ J) :=
    q.core (cores_short _ (mem_filter.mp u).1) (mem_filter.mp u).2
      (A:=B) (mem_filter.mp (mem_filter.mp u).1).2
  refine (sum_le_sum a).trans ?_
  rw [← mul_sum]
  have z : (∑ S ∈ J, ((fiberSet B S).card : ℝ)) ≤ (2:ℝ)^(2*k) * R^(2*k) := by
    exact_mod_cast h.incidence f J
  refine (mul_le_mul_of_nonneg_left z (mul_nonneg (by norm_num) (rho_pos _).le)).trans ?_
  rw [← mul_assoc,mul_comm _ (rho (4*k))]
  exact mul_le_mul_of_nonneg_right (cut_rate p) n.le

structure Test (x : X → Bit V) (y : Y → Bit V) (R k : ℕ) : Prop where
  spread : Sparse R (2*k) y
  orth : Orthogonal (band V (64*(2*k))) (signs x)
  pos : 2 ≤ k
  large : 2^35 * (2*k) ≤ R

variable [Nonempty X]

theorem Test.compress (b : Test x y R k) (f : Short (2*k) F) :
    ∃ H : Family V, Short k H ∧
      avg (fun v => flag (extra F H (y v))) ≤ rho (4*k) ∧
      avg (fun v => flag (extra H F (x v))) ≤ rho (4*k) := by
  obtain ⟨B,h,u⟩ := pack_cores f R
  have := b.pos
  have := b.large
  refine ⟨cutWidth k (cores R (2*k) B),cut_short,?_,?_⟩
  · refine le_trans (avg_mono (fun v => flag_mono (fun e => ⟨u _ e.1,e.2⟩)))
      (drop_cost b.spread f h (by omega) (by omega))
  exact (avg_mono fun v => flag_mono (fun e => ⟨cut_seen e.1,e.2⟩)).trans
    ((core_extra b.orth f h (by omega) b.large).trans (rho_antitone (by omega)))

end

/-! ### DNF -/

section
variable {V : Type} {F G : Family V} {r : ℕ} {x : Bit V}

def join (F G : Family V) :=
  (F ×ˢ G).image (fun z => z.1 ∪ z.2)

def mix (b : Bool) (F G : Family V) := if b then join F G else F ∪ G

def connective (b : Bool) (p q : Prop) := if b then p ∧ q else p ∨ q

theorem Short.mix_width (h : Short r F) (k : Short r G) (b : Bool) :
    Short (2*r) (mix b F G) := by
  intro T ht
  cases b
  · rcases mem_union.mp ht with t|t
    · have := h _ t; omega
    have := k _ t; omega
  obtain ⟨⟨S,U⟩,e,rfl⟩ := mem_image.mp (show T ∈ join F G from ht)
  obtain ⟨u,v⟩ := mem_product.mp e
  have hS : S.card ≤ r := h _ u
  have hU : U.card ≤ r := k _ v
  exact (card_union_le _ _).trans (by dsimp; omega)

theorem mix_sound (b : Bool) (e : seen (mix b F G) x) :
    connective b (seen F x) (seen G x) := by
  obtain ⟨T,ht,ht'⟩ := e
  cases b
  · rcases mem_union.mp ht with t|t
    · exact Or.inl ⟨_,t,ht'⟩
    exact Or.inr ⟨_,t,ht'⟩
  obtain ⟨⟨S,U⟩,e,rfl⟩ := mem_image.mp (show T ∈ join F G from ht)
  obtain ⟨u,v⟩ := mem_product.mp e
  exact ⟨⟨_,u,ht'.sub subset_union_left⟩,⟨_,v,ht'.sub subset_union_right⟩⟩

theorem mix_intro (b : Bool) (e : connective b (seen F x) (seen G x)) :
    seen (mix b F G) x := by
  cases b
  · change seen F _ ∨ seen G _ at e
    rcases e with ⟨T,t,v⟩|⟨T,t,v⟩
    · exact ⟨_,mem_union_left _ t,v⟩
    exact ⟨_,mem_union_right _ t,v⟩
  change seen F _ ∧ seen G _ at e
  obtain ⟨⟨S,s,v⟩,⟨U,t,w⟩⟩ := e
  refine ⟨S ∪ U,mem_image.mpr ⟨(S,U),mem_product.mpr ⟨s,t⟩,rfl⟩,?_⟩
  intro i hi
  exact (mem_union.mp hi).elim (v i) (w i)

theorem connective_le {p q u v : Prop} (b : Bool) (hp : p → u) (hq : q → v) :
    connective b p q → connective b u v := by
  cases b
  · exact Or.imp hp hq
  exact And.imp hp hq

end

/-! ### Simulation -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {G F : Family V} {R k s t : ℕ}
    {A : Pool (Bit V)} {f g : Bit (Bit V)}

def query (i : V) (z : Bit V) := z i

def Approx (x : X → Bit V) (y : Y → Bit V) (k s : ℕ) (A : Pool (Bit V)) :=
  ∃ (P : Bit Y) (N : Bit X),
    avg (fun v => flag (P v)) ≤ s * rho (4*k) ∧
    avg (fun v => flag (N v)) ≤ s * rho (4*k) ∧
    ∀ f ∈ A, ∃ F, Short k F ∧
      (∀ v, ¬P v → f (y v) → seen F (y v)) ∧
      (∀ v, ¬N v → seen F (x v) → f (x v))

theorem Test.start (p : Test x y R k) :
    Approx x y k 0 (source query) := by
  refine ⟨fun _ => False,fun _ => False,by simp [avg],by simp [avg],?_⟩
  have := p.pos
  rintro f (⟨i,rfl⟩|e)
  · refine ⟨{{i}},by simp [Short]; omega,?_,?_⟩
    · simp [query,seen,holds]
    simp [query,seen,holds]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with rfl|rfl
  · exact ⟨{∅},by simp [Short],by simp [seen,holds],fun _ _ _ => trivial⟩
  exact ⟨∅,by simp [Short],fun _ _ => False.elim,by simp [seen]⟩

theorem add_exception {X : Type} [Fintype X] {P Q : Bit X} {c : ℝ}
    (h : avg (fun x => flag (P x)) ≤ s * c) (k : avg (fun x => flag (Q x)) ≤ c) :
    avg (fun x => flag (P x ∨ Q x)) ≤ (↑(s+1:ℕ) : ℝ)*c := by
  refine (avg_mono (fun _ => flag_or _ _)).trans ?_
  rw [avg_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add h k

variable [Nonempty X]

theorem Approx.step (p : Test x y R k) (h : Approx x y k s A)
    (hf : f ∈ A) (hg : g ∈ A) (b : Bool) :
    Approx x y k (s+1) (insert (fun v => connective b (f v) (g v)) A) := by
  obtain ⟨P,N,hp,hn,w⟩ := h
  obtain ⟨F,u,a,c⟩ := w f hf
  obtain ⟨G,v,d,e⟩ := w g hg
  obtain ⟨H,j,t,r⟩ := p.compress (u.mix_width v b)
  let U := mix b F G
  refine ⟨fun i => P i ∨ extra U H (y i),fun i => N i ∨ extra H U (x i),
    add_exception hp t,add_exception hn r,?_⟩
  intro l el
  rcases Set.mem_insert_iff.mp el with rfl|ha
  · refine ⟨H,j,?_,?_⟩
    · intro i no z
      obtain ⟨no₀,no₁⟩ := not_or.mp no
      exact by_contra fun q => no₁ ⟨mix_intro b
        (connective_le b (a _ no₀) (d _ no₀) z),q⟩
    intro i no z
    obtain ⟨no₀,no₁⟩ := not_or.mp no
    have ui : seen U (x i) := by_contra fun q => no₁ ⟨z,q⟩
    exact connective_le b (c _ no₀) (e _ no₀) (mix_sound b ui)
  obtain ⟨J,q,o,r⟩ := w l ha
  exact ⟨J,q,fun i no => o i (not_or.mp no).1,fun i no => r i (not_or.mp no).1⟩

theorem Run.approx (p : Test x y R k)
    (h : Run (source query) A s t) (ht : t = 0) :
    Approx x y k s A := by
  induction h with
  | start => exact p.start
  | conj _ u v ih => exact (ih ht).step p u v true
  | disj _ u v ih => exact (ih ht).step p u v false
  | inv => contradiction

end

/-! ### Chosen -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {G F : Family V} {R k s t : ℕ}
    {A : Pool (Bit V)} {f g : Bit (Bit V)}

def hits (y : Y → Bit V) (F : Family V) := univ.filter fun v => seen F (y v)

def prob {U : Type} [Fintype U] (p : U → Prop) := avg fun v => flag (p v)

omit [Fintype V] in
theorem hits_card (y : Y → Bit V) (F : Family V) :
    ((hits y F).card : ℝ) = prob (fun v => seen F (y v)) * Fintype.card Y := by
  by_cases n : Nonempty Y
  · rw [prob,avg,div_mul_cancel₀ _ (by positivity),count_flags]; rfl
  have : IsEmpty Y := not_nonempty_iff.mp n
  simp [hits]

omit [Fintype V] in
theorem rare_forced (q : Sparse R (2*k) y) {S : Finset V} (l : S.card ≤ k) (n : S.Nonempty) :
    (R:ℝ)^S.card * ((univ.filter fun v => holds (y v) S).card : ℝ) ≤
    (1/16:ℝ) * Fintype.card Y := by
  by_cases z : Nonempty Y
  · have p := q S (by omega)
    rw [avg,count_flags,← mul_div_assoc] at p
    have a : rho (24*S.card) ≤ rho 6 := rho_antitone (by have := card_pos.mpr n; omega)
    have h : 3 * rho (24*S.card) ≤ 1 / 16 := by
      have b : rho 6 = 1/64 := by norm_num [rho]
      linarith
    exact (div_le_iff₀ (by positivity)).mp (p.trans h)
  have : IsEmpty Y := not_nonempty_iff.mp z
  simp

omit [Fintype V] in
theorem chosen_spread (q : Sparse R (2*k) y) (l : Short k F)
    (large : 1/16 ≤ prob (fun v => seen F (y v))) :
    Spread R (hits y F) (fun v => pick F (y v)) := by
  intro S
  by_cases n : S.Nonempty
  · let B := (hits y F).filter fun v => S ⊆ pick F (y v)
    by_cases b : B.Nonempty
    · obtain ⟨v,u⟩ := b
      have d : S.card ≤ k :=
        (card_le_card (mem_filter.mp u).2).trans (l.picked (y v))
      have j : B ⊆ univ.filter (fun v => holds (y v) S) := by
        intro w a
        exact mem_filter.mpr ⟨mem_univ _,(pick_held _ _).sub (mem_filter.mp a).2⟩
      refine (Nat.mul_le_mul_left _ (card_le_card j)).trans ?_
      have a := (rare_forced q d n).trans (mul_le_mul_of_nonneg_right large (by positivity))
      rw [← hits_card] at a
      exact_mod_cast a
    change R^S.card * B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp b,card_empty,mul_zero]
    exact Nat.zero_le _
  simp [not_nonempty_iff_eq_empty.mp n]

variable [Nonempty Y]

omit [Fintype V] in
theorem chosen_petals (q : Sparse R (2*k) y) (l : Short k F)
    (large : 1/16 ≤ prob (fun v => seen F (y v))) :
    Sprouts R (2*k) F ∅ := by
  have n : (hits y F).Nonempty := by
    have a : 0 < ((hits y F).card : ℝ) := by
      rw [hits_card]
      exact mul_pos (lt_of_lt_of_le (by norm_num) large) (by positivity)
    exact card_pos.mp (by exact_mod_cast a)
  refine ⟨Y,hits y F,fun v => pick F (y v),n,chosen_spread q l large,
    fun v _ => (l.picked _).trans (by omega),?_⟩
  intro v u
  exact ⟨_,pick_mem (mem_filter.mp u).2,subset_union_right⟩

variable [Nonempty X]

theorem Test.output (p : Test x y R k) (l : Short k F)
    (large : 1/16 ≤ prob (fun v => seen F (y v))) :
    prob (fun v => ¬seen F (x v)) ≤ rho (20*(2*k)) := by
  have := p.pos
  have a : Short (2*k) F := fun S s => (l S s).trans (by omega)
  have b : Short (2*k) ({∅} : Family V) := by simp [Short]
  refine le_trans (avg_mono (fun v => flag_mono
    (fun h => ⟨⟨∅,mem_singleton_self _,by simp [holds]⟩,h⟩)))
    (comparison p.orth a b ?_ (by omega) p.large)
  intro T t
  rw [mem_singleton.mp t]
  exact chosen_petals p.spread l large

end

/-! ### Separation -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {G F : Family V} {R k s t : ℕ}
    {A : Pool (Bit V)} {f g : Bit (Bit V)}

omit [Fintype V] in
theorem prob_bound {U : Type} [Fintype U] {f g P : U → Prop}
    (h : ∀ v, ¬P v → f v → g v) :
    prob f ≤ prob P + prob g := by
  unfold prob
  rw [← avg_add]
  exact avg_mono fun v => (flag_mono (p:=f v) (q:=P v ∨ g v) fun e =>
    or_iff_not_imp_left.mpr fun n => h _ n e).trans (flag_or _ _)

theorem cost_bound (hs : s ≤ 2^k) (p : 2 ≤ k) :
    (s:ℝ) * rho (4*k) ≤ 1/64 := by
  have a : (s:ℝ) ≤ 2^k := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right a (rho_pos _).le).trans ?_
  rw [show 4*k = k + 3*k by omega,rho_add,← mul_assoc,rho_cancel,one_mul]
  exact (rho_antitone (show 6 ≤ 3*k by omega)).trans (by norm_num [rho])

variable [Nonempty X] [Nonempty Y]

theorem Test.gap (p : Test x y R k) (h : Circuit query f s 0) (hs : s ≤ 2^k) :
    prob (fun v => f (y v)) - prob (fun v => f (x v)) ≤ 1/8 := by
  obtain ⟨_,a,_,run,mem,ha,hz⟩ := h
  obtain ⟨P,N,hP,hN,u⟩ := run.approx p (by omega)
  obtain ⟨F,w,l,r⟩ := u f (mem rfl)
  have pP : prob P ≤ 1/64 := hP.trans (cost_bound (ha.trans hs) p.pos)
  have pN : prob N ≤ 1/64 := hN.trans (cost_bound (ha.trans hs) p.pos)
  have L := prob_bound l
  have M := prob_bound r
  by_cases large : 1/16 ≤ prob (fun v => seen F (y v))
  · have lo := (p.output w large).trans
      (rho_antitone (show 6 ≤ 20*(2*k) by have := p.pos; omega))
    have hi : prob (fun v => f (y v)) ≤ 1 := avg_upper fun _ => flag_le _
    have a : 1 ≤ prob (fun v => seen F (x v)) + prob (fun v => ¬seen F (x v)) := by
      unfold prob
      rw [← avg_add]
      apply avg_lower
      intro v
      by_cases e : seen F (x v) <;> simp [e]
    have b : rho 6 = 1/64 := by norm_num [rho]
    linarith
  have q : 0 ≤ prob (fun v => f (x v)) := avg_nn fun _ => flag_nn _
  linarith

theorem Test.hard (p : Test x y R k) (u : ∀ v, f (y v)) (w : ∀ v, ¬f (x v))
    (h : Randomized query f s 0) : 2^k < s := by
  by_contra! hs
  obtain ⟨K,i,c,z,hz,g⟩ := h
  have hi := c.le fun j => p.gap (hz j) hs
  unfold prob at hi
  rw [c.sub,c.avg,c.avg,c.const] at hi
  have hp := avg_lower fun v => (g (y v)).1 (u v)
  have hn := avg_upper fun v => (g (x v)).2 (w v)
  linarith

end

end MonotoneClique

#print axioms MonotoneClique.Packed.size
#print axioms MonotoneClique.Packed.add
#print axioms MonotoneClique.packed_max
#print axioms MonotoneClique.Tight.filled
#print axioms MonotoneClique.Tight.sprout
#print axioms MonotoneClique.cores_short
#print axioms MonotoneClique.pack_cores
#print axioms MonotoneClique.core_extra
#print axioms MonotoneClique.Packed.incidence
#print axioms MonotoneClique.Sparse.core
#print axioms MonotoneClique.cut_short
#print axioms MonotoneClique.cut_seen
#print axioms MonotoneClique.cut_extra
#print axioms MonotoneClique.cut_rate
#print axioms MonotoneClique.drop_cost
#print axioms MonotoneClique.Test.compress
#print axioms MonotoneClique.Short.mix_width
#print axioms MonotoneClique.mix_sound
#print axioms MonotoneClique.mix_intro
#print axioms MonotoneClique.connective_le
#print axioms MonotoneClique.Test.start
#print axioms MonotoneClique.add_exception
#print axioms MonotoneClique.Approx.step
#print axioms MonotoneClique.Run.approx
#print axioms MonotoneClique.hits_card
#print axioms MonotoneClique.rare_forced
#print axioms MonotoneClique.chosen_spread
#print axioms MonotoneClique.chosen_petals
#print axioms MonotoneClique.Test.output
#print axioms MonotoneClique.prob_bound
#print axioms MonotoneClique.cost_bound
#print axioms MonotoneClique.Test.gap
#print axioms MonotoneClique.Test.hard
