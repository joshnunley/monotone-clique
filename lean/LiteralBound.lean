import Compression
import Model

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Reveal -/

section
variable {X Y V W : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype V] [Fintype W] {k t l d R K : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {π : Bit V → Graph W d}

def Covers (x : X → Bit V) (k : ℕ) :=
  ∀ S : Finset V, S.card ≤ k → ∃ i, holds (x i) S

omit [Fintype Y] [Nonempty Y] in
theorem covers_of_orthogonal (p : Orthogonal (band V l) (signs x)) :
    Covers x l := by
  intro S h
  have a (T : Finset V) (m : T ∈ S.powerset) (u : T ≠ ∅) : avg (signs x T) = 0 := by
    have z := p.zero T (mem_band.mpr ((card_le_card (mem_powerset.mp m)).trans h)) ∅
      (mem_band.mpr (by simp)) u
    simpa only [dot,show signs x ∅ = fun _ => 1 by ext; simp [signs],mul_one] using z
  have e : avg (fun i => ∏ j ∈ S, (1+signBit (x i j))) = 1 := by
    simp_rw [prod_one_add S]
    change avg (fun i => ∑ T ∈ S.powerset, signs x T i) = 1
    rw [avg_sum S.powerset (fun i T => signs x T i)]
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) a]
    exact (congrArg avg (show signs x ∅ = fun _ => 1 by ext; simp [signs])).trans (avg_const _)
  by_contra! no
  have n (i : X) : (∏ j ∈ S, (1+signBit (x i j))) = 0 := by
    obtain ⟨j,hj,g⟩ := not_forall₂.mp (no i)
    exact prod_eq_zero hj (by simp [signBit,g])
  simp_rw [n,avg_const] at e
  exact zero_ne_one e

def Reveals (π : Bit V → Graph W d) (T : Finset W) (U : Finset V) :=
  ∀ a, completeOn (π a) T → holds a U

omit [Fintype W] [Fintype V] [Fintype X] [Nonempty X] in
theorem edge_literal (wire : ∀ E, entry E ∘ π ∈ source query)
    {a b : Bit V} {E : Edge W d} (u : π a E) (v : ¬π b E) :
    ∃ i, ¬b i ∧ ∀ c, π c E → c i := by
  rcases wire E with ⟨i,h⟩|h
  · have w (c : Bit V) : c i = π c E := congrFun h c
    exact ⟨i,w b ▸ v,fun c => Eq.mpr (w c)⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with t|t
  · exact False.elim (v (Eq.mpr (congrFun t b) trivial))
  exact False.elim (Eq.mp (congrFun t a) u)

omit [Fintype W] [Fintype V] [Fintype X] [Nonempty X] in
theorem expose (wire : ∀ E, entry E ∘ π ∈ source query) (u : Covers x k)
    (neg : ∀ i, ¬Clique W d K (π (x i))) {a : Bit V} (yes : Clique W d K (π a)) (l : t ≤ k) :
    ∃ T U, completeOn (π a) T ∧ T.card ≤ d*t ∧ U.card = t ∧ Reveals π T U := by
  obtain ⟨S,s,c⟩ := yes
  suffices ∃ T U, T ⊆ S ∧ T.card ≤ d*t ∧ U.card = t ∧ Reveals π T U by
    obtain ⟨T,U,b,g,e,r⟩ := this
    exact ⟨T,U,c.cut b,g,e,r⟩
  induction t with
  | zero => exact ⟨∅,∅,empty_subset _,by simp,by simp,by simp [Reveals,holds]⟩
  | succ t ih =>
    obtain ⟨T,U,h,g,e,r⟩ := ih (by omega)
    obtain ⟨j,m⟩ := u U (by omega)
    have w : ¬completeOn (π (x j)) S := fun z => neg j ⟨S,s,z⟩
    obtain ⟨E,b,no⟩ := not_forall₂.mp w
    obtain ⟨i,n,v⟩ := edge_literal wire (c E b) no
    have a₁ : i ∉ U := fun q => n (m i q)
    have y := union_subset h b
    refine ⟨T ∪ E.val,insert i U,y,?_,by rw [card_insert_of_notMem a₁,e],?_⟩
    · exact (card_union_le _ _).trans (by rw [E.property,mul_add,mul_one]; omega)
    intro z hz w hw
    rcases mem_insert.mp hw with rfl|uw
    · exact v z (hz E subset_union_right)
    exact r z (hz.cut subset_union_left) w uw

end

/-! ### Literal Limit -/

section
variable {X Y V W : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype V] [Fintype W] {k t l d R K : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {π : Bit V → Graph W d}

def RareAt (R k : ℕ) (y : Y → Bit V) :=
  ∀ U : Finset V, U.card = k → (R:ℝ)^k * prob (fun j => holds (y j) U) ≤ 1

omit [Fintype V] [Nonempty Y] in
theorem Sparse.rare (h : Sparse R (2*k) y) (a : 2 ≤ k) : RareAt R k y := by
  intro U u
  have z := h U (by omega)
  rw [u] at z
  refine z.trans ?_
  have e := rho_antitone (show 2 ≤ 24*k by omega)
  have w : rho 2 = 1/4 := by norm_num [rho]
  linarith

omit [Fintype V] [Nonempty Y] [Fintype W] in
theorem reveal_rare (u : RareAt R k y) (T : Finset W) :
    (R:ℝ)^k * prob (fun j => completeOn (π (y j)) T ∧ ∃ U, U.card = k ∧ Reveals π T U) ≤ 1 := by
  by_cases a : ∃ U, U.card = k ∧ Reveals π T U
  · obtain ⟨U,v,w⟩ := a
    exact (mul_le_mul_of_nonneg_left
      (avg_mono fun _ => flag_mono fun z => w _ z.1) (by positivity)).trans (u U v)
  simp [a,prob,avg]

omit [Fintype X] [Nonempty X] [Fintype V] in
theorem literal_count (wire : ∀ E, entry E ∘ π ∈ source query)
    (u : Covers x k) (a : RareAt R k y)
    (neg : ∀ i, ¬Clique W d K (π (x i))) (pos : ∀ j, Clique W d K (π (y j))) :
    R^k ≤ (band W (d*k)).card := by
  let g (j : Y) (T : Finset W) := completeOn (π (y j)) T ∧ ∃ U, U.card = k ∧ Reveals π T U
  have e : 1 ≤ prob (fun j => ∃ T ∈ band W (d*k), g j T) := by
    apply avg_lower
    intro j
    obtain ⟨T,U,h,l,m,r⟩ := expose wire u neg (pos j) le_rfl
    exact (flag_yes ⟨T,mem_band.mpr l,h,U,m,r⟩).symm.le
  have w := mul_le_mul_of_nonneg_left (e.trans (avg_union _ g)) (show 0 ≤ (R:ℝ)^k by positivity)
  rw [mul_one,mul_sum] at w
  have t := w.trans (sum_le_sum fun T _ => reveal_rare (π:=π) a T)
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  exact_mod_cast t

theorem Test.literal_count (p : Test x y R k) (wire : ∀ E, entry E ∘ π ∈ source query)
    (neg : ∀ i, ¬Clique W d K (π (x i))) (pos : ∀ j, Clique W d K (π (y j))) :
    R^k ≤ (band W (d*k)).card :=
  MonotoneClique.literal_count wire (fun S l => covers_of_orthogonal p.orth S (by omega))
    (p.spread.rare p.pos) neg pos

end

/-! ### Barrier -/

section
variable {X Y V W : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype V] [Fintype W] {k t l d R K : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {π : Bit V → Graph W d}

theorem band_choose (V : Type) [Fintype V] (l : ℕ) :
    (band V l).card ≤ (Fintype.card V+l).choose l := by
  let P := (univ : Finset V).disjSum (range l)
  have g : (band V l).card ≤ (P.powersetCard l).card := by
    apply card_le_card_of_injOn (fun S => S.disjSum (range (l-S.card)))
    · intro S h
      have v := mem_band.mp h
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro z hz
        rcases mem_disjSum.mp hz with ⟨i,_,rfl⟩|⟨j,m,rfl⟩
        · exact inl_mem_disjSum.mpr (mem_univ _)
        exact inr_mem_disjSum.mpr (mem_range.mpr ((mem_range.mp m).trans_le (Nat.sub_le _ _)))
      rw [card_disjSum,card_range,Nat.add_sub_of_le v]
    exact fun _ _ _ _ h => (disjSum_inj.mp h).1
  simpa [P,card_powersetCard] using g

theorem binom_twice (n : ℕ) : (2*n).choose n ≤ 4^n := by
  let S := range (2*n)
  have e : S.powersetCard n ⊆ S.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have a := card_le_card e
  rw [card_powersetCard,card_powerset,card_range,pow_mul] at a
  exact a

theorem entropy_bound (n k : ℕ) :
    k^k * n.choose k ≤ (4*n)^k := by
  have a := Nat.pow_sub_le_descFactorial (2*k) k
  have b : k^k ≤ k.factorial * 4^k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose] at a
    exact (Nat.pow_le_pow_left (by omega) _).trans
      (a.trans (Nat.mul_le_mul_left _ (binom_twice k)))
  have c := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at c
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_comm k.factorial,mul_assoc]
  exact Nat.mul_le_mul_left _ c

theorem Test.projection_limit (p : Test x y R k) (wire : ∀ E, entry E ∘ π ∈ source query)
    (neg : ∀ i, ¬Clique W d K (π (x i))) (pos : ∀ j, Clique W d K (π (y j))) :
    (d*k)^d * R ≤ (4*(Fintype.card W+d*k))^d := by
  have a := (p.literal_count wire neg pos).trans (band_choose W (d*k))
  have e := (Nat.mul_le_mul_left ((d*k)^(d*k)) a).trans
    (entropy_bound (Fintype.card W+d*k) (d*k))
  rw [pow_mul,pow_mul,← mul_pow] at e
  exact (Nat.pow_le_pow_iff_left (by have := p.pos; omega)).mp e

theorem Test.graph_limit {π : Bit V → Graph W 2}
    (p : Test x y R k) (wire : ∀ E, entry E ∘ π ∈ source query)
    (neg : ∀ i, ¬Clique W 2 K (π (x i))) (pos : ∀ j, Clique W 2 K (π (y j))) :
    2^30*k^3 ≤ (Fintype.card W)^2 := by
  have z := p.projection_limit wire neg pos
  have a := Nat.mul_le_mul_left ((2*k)^2) p.large
  have u : 2*k^2 ≤ k^3 := by
    have g := Nat.mul_le_mul_right (k^2) p.pos
    rw [pow_succ' k 2]
    exact g
  have w := sq_nonneg ((Fintype.card W:ℤ)-2*k)
  zify at z a u ⊢
  linarith only [z,a,u,w,sq_nonneg (k:ℤ)]

end

end MonotoneClique

#print axioms MonotoneClique.covers_of_orthogonal
#print axioms MonotoneClique.edge_literal
#print axioms MonotoneClique.expose
#print axioms MonotoneClique.Sparse.rare
#print axioms MonotoneClique.reveal_rare
#print axioms MonotoneClique.literal_count
#print axioms MonotoneClique.Test.literal_count
#print axioms MonotoneClique.band_choose
#print axioms MonotoneClique.binom_twice
#print axioms MonotoneClique.entropy_bound
#print axioms MonotoneClique.Test.projection_limit
#print axioms MonotoneClique.Test.graph_limit
