import Scores
import Compression
import LiteralBound

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Tight Block -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}

theorem tighten_value (l : LocalValue k f) (n : B.Nonempty)
    (h : ∀ j ∈ B, stretch D k f U < f (y j)) :
    ∃ S : Finset V, Disjoint S U ∧ 0 < S.card ∧ S.card ≤ k ∧
      B.card < D^S.card * (B.filter fun j => holds (y j) S).card := by
  choose T a b u using fun j => l.2 (y j)
  let Z j := T j \ U
  have t (j : Y) : (Z j).card ≤ k := (card_le_card sdiff_subset).trans (a j)
  have v : ¬Spread D B Z := by
    intro z
    obtain ⟨i,m,c⟩ := exists_min_image B (fun j => f (y j)) n
    apply (h i m).not_ge
    rw [← u]
    refine le_sup' (fun T => f (mark T)) (s:=attainedAt D k f U)
      (b:=T i) (mem_filter.mpr ⟨mem_band.mpr (a i),Y,B,Z,n,z,fun j _ => t j,?_⟩)
    intro j jB
    refine ⟨T j,mem_filter.mpr ⟨mem_band.mpr (a j),by dsimp; rw [u,u]; exact c j jB⟩,?_⟩
    intro r w
    by_cases e : r ∈ U
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_sdiff.mpr ⟨w,e⟩)
  unfold Spread at v
  push Not at v
  obtain ⟨S,q⟩ := v
  have nz : 0 < (B.filter fun j => S ⊆ Z j).card := Nat.pos_of_ne_zero (by
    intro e
    rw [e,mul_zero] at q
    omega)
  obtain ⟨j,c⟩ := card_pos.mp nz
  have i := (mem_filter.mp c).2
  refine ⟨S,Disjoint.mono_left i sdiff_disjoint,?_,(card_le_card i).trans (t j),
    q.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  · by_contra! f
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero f)] at q
    simp at q
  intro j jB
  obtain ⟨e,f⟩ := mem_filter.mp jB
  exact mem_filter.mpr ⟨e,(b j).sub (Subset.trans f sdiff_subset)⟩

end

/-! ### Thin Leaf -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}
variable [Fintype Y] [Nonempty Y]

def toll (D R k b u : ℕ) := 2^(6*k) * R^k * D^u * b

omit [Fintype V] in
theorem end_toll (h : D ≤ R) (q : Sparse R (2*k) y)
    (b : 0 < k) (l : k ≤ U.card) (a : U.card ≤ 2*k)
    (g : ∀ j ∈ B, holds (y j) U) :
    toll D R k B.card U.card ≤ D^k * Fintype.card Y := by
  have p := q U a
  rw [avg,count_flags,← mul_div_assoc] at p
  have u : 3 * rho (24*U.card) ≤ rho (6*k) := by
    have i := rho_antitone (show 6*k+2 ≤ 24*U.card by omega)
    rw [rho_add] at i
    have j : rho 2 = 1/4 := by norm_num [rho]
    rw [j] at i
    linarith [rho_pos (6*k)]
  have v := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Y)).mp (p.trans u)
  have c : B ⊆ univ.filter fun j => holds (y j) U :=
    fun j m => mem_filter.mpr ⟨mem_univ _,g j m⟩
  have z : 2^(6*k)*R^U.card*B.card ≤ Fintype.card Y := by
    refine (Nat.mul_le_mul_left _ (card_le_card c)).trans ?_
    rw [mul_assoc]
    have m := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 2^(6*k) by positivity)
    rw [← mul_assoc _ (rho (6*k)),rho_cancel,one_mul] at m
    exact_mod_cast m
  have e : 2^(6*k)*R^k*D^U.card ≤ D^k*(2^(6*k)*R^U.card) := by
    conv => lhs; rhs; rw [← Nat.add_sub_of_le l,pow_add]
    conv => rhs; rhs; rhs; rw [← Nat.add_sub_of_le l,pow_add]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h (U.card-k)))) ?_
    exact le_of_eq (by ring)
  unfold toll
  refine (Nat.mul_le_mul_right _ e).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ z

theorem toll_step {b i c u : ℕ} (w : b ≤ D^i * c) :
    toll D R k b u ≤ toll D R k c (u+i) := by
  unfold toll
  rw [pow_add,← mul_assoc, mul_assoc _ (D^i)]
  exact Nat.mul_le_mul_left _ w

end

/-! ### Depletion -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}

def depleted (D k : ℕ) (g : E → Bit V → ℝ) (J : Finset E) (U : Finset V) (z : Bit V) :=
  ∀ T : Finset V, U ⊆ T → T.card < k → holds z T →
    ¬ ∀ i ∈ J, g i z ≤ stretch D k (g i) T

theorem depleted.more {z : Bit V} (a : depleted D k g J U z) (u : U ⊆ S) :
    depleted D k g J S z :=
  fun _ v => a _ (u.trans v)

theorem depleted.drop {z : Bit V} {i : E} (a : depleted D k g J U z)
    (h : g i z ≤ stretch D k (g i) U) : depleted D k g (J.erase i) U z := by
  intro T v b s f
  apply a T v b s
  intro j u
  by_cases e : j = i
  · subst j
    exact h.trans (stretch_mono _ _ _ v)
  exact f j (mem_erase.mpr ⟨e,u⟩)

omit [Fintype V] in
theorem thin_split {i : E} (m : i ∈ J) (v : U.card < k) :
    (k-U.card+J.card).choose J.card =
      (k-U.card+(J.erase i).card).choose (J.erase i).card +
      (k-U.card-1+J.card).choose J.card := by
  have r := card_erase_add_one m
  rw [← r,show k-U.card+((J.erase i).card+1) =
    (k-U.card+(J.erase i).card).succ by omega,Nat.choose_succ_succ,
    show k-U.card-1+((J.erase i).card+1) = k-U.card+(J.erase i).card by omega]

end

/-! ### Thinning -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}
variable [Fintype Y] [Nonempty Y]

set_option maxHeartbeats 800000 in
theorem thin_induction {B : Finset Y} {U : Finset V} {J : Finset E}
    (q : Sparse R (2*k) y) (l : ∀ i, LocalValue k (g i)) (p : 0 < k) (d : D ≤ R)
    (a : U.card ≤ 2*k) (b : ∀ j ∈ B, holds (y j) U)
    (w : ∀ j ∈ B, depleted D k g J U (y j)) :
    toll D R k B.card U.card ≤ D^k * Fintype.card Y * (k-U.card+J.card).choose J.card := by
  by_cases z : k ≤ U.card
  · exact (end_toll d q p z a b).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
  by_cases n : B.Nonempty
  case neg => simp [toll,not_nonempty_iff_eq_empty.mp n]
  have nj : J.Nonempty := by
    obtain ⟨j,m⟩ := n
    by_contra! e
    exact w j m U Subset.rfl (by omega) (b j m) (by simp [e])
  obtain ⟨i,m⟩ := nj
  have c := card_erase_add_one m
  let P (j : Y) := g i (y j) ≤ stretch D k (g i) U
  let bad := B.filter fun j => ¬P j
  have e : toll D R k B.card U.card =
      toll D R k (B.filter P).card U.card + toll D R k bad.card U.card := by
    unfold toll bad
    rw [← mul_add,card_filter_add_card_filter_not]
  rw [e,thin_split m (by omega),mul_add]
  apply Nat.add_le_add
  · exact thin_induction (U:=U) (J:=J.erase i) (B:=B.filter P) q l p d a
      (fun _ h => b _ (mem_filter.mp h).1)
      (fun _ h => (w _ (mem_filter.mp h).1).drop (mem_filter.mp h).2)
  by_cases nb : bad.Nonempty
  case neg => simp [toll,not_nonempty_iff_eq_empty.mp nb]
  obtain ⟨S,s,r,t,u⟩ := tighten_value (U:=U) (D:=D) (y:=y) (l i) nb
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  let C := bad.filter fun j => holds (y j) S
  have base : C ⊆ B := Subset.trans (filter_subset _ _) (filter_subset _ _)
  have inc : (U ∪ S).card = U.card + S.card := card_union_of_disjoint s.symm
  refine (toll_step u.le).trans ?_
  rw [← inc]
  have ih := thin_induction (B:=C) (J:=J) (U:=U ∪ S) q l p d (by omega)
    (fun j h v m => (mem_union.mp m).elim (b j (base h) v) ((mem_filter.mp h).2 v))
    (fun j h => (w j (base h)).more subset_union_left)
  exact ih.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
termination_by k - U.card + J.card
decreasing_by all_goals omega

end

/-! ### Thin Rate -/

section
variable {V X Y E : Type} [Fintype V] {U S : Finset V} {B : Finset Y} {J : Finset E}
    {x : X → Bit V} {y : Y → Bit V} {R D k s t : ℕ}
    {f : Bit V → ℝ} {g : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}
variable [Fintype Y] [Nonempty Y]

theorem history_cost (r : 2^35*(k+t) ≤ R) :
    (2^35*k)^k * (k+t).choose t ≤ 2^(2*k) * R^k := by
  rw [← Nat.choose_symm_add,mul_pow,mul_assoc]
  refine (Nat.mul_le_mul_left _ (entropy_bound (k+t) k)).trans ?_
  rw [← mul_pow,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem overflow (q : Sparse R (2*k) y) (l : ∀ i, LocalValue k (g i)) (p : 0 < k)
    (r : 2^35*(k+J.card) ≤ R) :
    prob (fun j => depleted (2^35*k) k g J ∅ (y j)) ≤ rho (4*k) := by
  let P (j : Y) := depleted (2^35*k) k g J ∅ (y j)
  let A := univ.filter P
  have e := thin_induction (D:=2^35*k) (J:=J) (U:=∅) (B:=A) q l p (by omega)
    (by simp) (by simp [holds]) (fun _ h => (mem_filter.mp h).2)
  rw [toll,card_empty,pow_zero,mul_one,Nat.sub_zero,mul_right_comm _ (Fintype.card Y)] at e
  have a := e.trans (Nat.mul_le_mul_right _ (history_cost r))
  have h : 2^(4*k)*A.card ≤ Fintype.card Y := by
    have z : 0 < 2^(2*k)*R^k := by
      have : 0 < R := by omega
      positivity
    apply le_of_mul_le_mul_left _ z
    refine le_trans (le_of_eq ?_) a
    rw [show 6*k = 2*k+4*k by omega,pow_add]
    ring
  rw [prob,avg,count_flags,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Y)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(4*k) by positivity)
  rw [← mul_assoc,rho_cancel,one_mul]
  exact_mod_cast h

end

end MonotoneClique

#print axioms MonotoneClique.tighten_value
#print axioms MonotoneClique.end_toll
#print axioms MonotoneClique.toll_step
#print axioms MonotoneClique.depleted.more
#print axioms MonotoneClique.depleted.drop
#print axioms MonotoneClique.thin_split
#print axioms MonotoneClique.thin_induction
#print axioms MonotoneClique.history_cost
#print axioms MonotoneClique.overflow
