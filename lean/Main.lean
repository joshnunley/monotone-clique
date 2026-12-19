import Encoding
import Verifier

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Wide Cost -/

section
variable {W : Type} [Fintype W] {n K s : ℕ}

def budget (δ L M : ℕ) := 2^36*L*(Nat.log 2 M+61+δ)^6

theorem digit_budget (L M : ℕ) (h : 0 < L) (u : L ≤ M)
    (b : 1+Nat.log 2 M+60 ≤ δ*l) (e : δ*l ≤ 1+Nat.log 2 M+60+δ) :
    8*required δ (1+Nat.log 2 L) l ≤ budget δ L M ∧
    (2*(2^14*2^(1+Nat.log 2 L)*δ*2^l))^δ ≤ (2^17*L*δ)^δ * (2^61*M) := by
  have y : 0 < M := by omega
  have w := Nat.log_mono_right (b:=2) u
  have d : 2^(1+Nat.log 2 L) ≤ 2*L := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 h.ne')
  constructor
  · refine (Nat.mul_le_mul_left 8 (price_bound _ (by omega : 1+Nat.log 2 L+60 ≤ δ*l))).trans ?_
    calc
      _ ≤ 8*(2^32*(2*L)*(Nat.log 2 M+61+δ)^6) := by gcongr; omega
      _ = budget δ L M := by unfold budget; ring
  have m : (2^l)^δ ≤ 2^δ * (2^61*M) := by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show l*δ ≤ δ+(61+Nat.log 2 M) by rw [mul_comm]; omega)).trans ?_
    rw [pow_add,pow_add 2 61]
    gcongr
    exact Nat.pow_log_le_self _ y.ne'
  rw [← mul_assoc,mul_pow]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left
    (show 2*(2^14*2^(1+Nat.log 2 L)*δ) ≤ 2*(2^14*(2*L)*δ) by gcongr) _) m).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact le_of_eq (by rw [show 2*(2^14*(2*L)*δ)*2 = 2^17*L*δ by ring])

theorem budget_power (a : 2 ≤ δ) (L M : ℕ) (h : 0 < M) :
    (budget δ L M)^δ ≤ (2^68*δ^6)^δ * L^δ * M := by
  let j := Nat.log 2 M / δ
  have f : Nat.log 2 M + 61 + δ ≤ δ*(j+33) := by
    rw [mul_add]
    have i := Nat.mod_add_div (Nat.log 2 M) δ
    have u := Nat.mod_lt (Nat.log 2 M) (show 0 < δ by omega)
    unfold j
    omega
  have v : (2^j)^δ ≤ M := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ h.ne')
  have e : budget δ L M ≤ 2^68*δ^6*L*2^j := by
    unfold budget
    calc
      _ ≤ 2^36*L*(δ*(j+33))^6 := by gcongr
      _ ≤ 2^36*L*(δ^6*(33^6*2^j)) := by rw [mul_pow]; gcongr; exact absorb_log j
      _ = (2^36*33^6)*δ^6*L*2^j := by ring
      _ ≤ _ := by gcongr; norm_num
  refine (Nat.pow_le_pow_left e δ).trans ?_
  rw [mul_pow,mul_pow (2^68*δ^6) L]
  exact Nat.mul_le_mul_left _ v

end

/-! ### Wide Clique -/

section
variable {W : Type} [Fintype W] {δ j k n K l s t : ℕ}

theorem wide_uniform (a : 2 ≤ δ) (z : WideCoins entry (Clique W δ K) s t) :
    let L := Nat.log 2 s + 1
    let M := max L t
    min K (Fintype.card W-K) < budget δ L M ∨
      (Fintype.card W-K)^δ < (2^17*L*δ)^δ * (2^61*M) := by
  intro L M
  let j := 1+Nat.log 2 L
  obtain ⟨l,b,e⟩ := round_digits (1+Nat.log 2 M) a
  obtain ⟨r,c⟩ := digit_budget L M (Nat.succ_pos _) (le_max_left _ _) b e
  by_contra! w
  obtain ⟨w,q⟩ := w
  have u := w.trans (min_le_left _ _)
  have v := w.trans (min_le_right _ _)
  have fit : 2*(2^14*2^j*δ*2^l) ≤ Fintype.card W-K :=
    le_of_not_gt fun h => (c.trans q).not_gt (Nat.pow_lt_pow_left h (by omega))
  have i : 0 < 2^14*2^j*δ*2^l := by positivity
  have k := room_bound δ j l
  change 8*required δ j l ≤ budget δ L M at r
  have x := Nat.log_mono_right (b:=2) (show L ≤ M from le_max_left _ _)
  have d : j+60 ≤ δ*l := by unfold j; omega
  have m : t ≤ 2^(1+Nat.log 2 M) := by
    rw [add_comm]
    exact le_trans (le_max_right _ _) (Nat.lt_pow_succ_log_self (by decide) M).le
  have tq : 2^60*t ≤ 2^(δ*l) := by
    refine (Nat.mul_le_mul_left _ m).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := wide_scale (j:=j) (by unfold j; omega) a d (by omega) (by omega) tq z
  have y := Nat.le_log_of_pow_le (show 1 < 2 by decide) g.le
  have d : L < 2^j := by
    unfold j
    rw [add_comm]
    exact Nat.lt_pow_succ_log_self (by decide) L
  unfold L at d
  omega

theorem wide_clique (a : 2 ≤ δ) (z : WideCoins entry (Clique W δ K) s t) :
    let L := Nat.log 2 s + 1
    (min K (Fintype.card W-K))^δ < (2^68*δ^6)^δ * L^δ * max L t := by
  intro L
  let M := max L t
  have p : 0 < M := (Nat.succ_pos _).trans_le (le_max_left _ _)
  rcases wide_uniform a z with b|b
  · exact (Nat.pow_lt_pow_left b (by omega)).trans_le (budget_power a L M p)
  refine (Nat.pow_le_pow_left (min_le_right _ _) _).trans_lt (b.trans_le ?_)
  change (2^17*L*δ)^δ * (2^61*M) ≤ _
  have h : 2^61 ≤ (2^31)^δ := (show 2^61 ≤ (2^31)^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) a)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_pow]
  have u : δ ≤ δ^6 := (pow_one δ).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [show 2^17*L*δ*2^31 = 2^48*δ*L by ring]
  gcongr <;> norm_num

theorem wide_half (a : 2 ≤ δ) (z : WideCoins entry (Clique (Fin n) δ (n/2)) s t) :
    (n/2)^δ < (2^68*δ^6)^δ * (Nat.log 2 s + 1)^δ * max (Nat.log 2 s + 1) t := by
  have b := wide_clique a z
  simpa only [Fintype.card_fin,min_eq_left (show n/2 ≤ n-n/2 by omega)] using b

theorem wide_graph (z : WideCoins entry (Clique (Fin n) 2 (n/2)) s t) :
    (n/2)^2 < 2^148 * (Nat.log 2 s + 1)^2 * max (Nat.log 2 s + 1) t :=
  wide_half (by decide) z

end

end MonotoneClique

#print axioms MonotoneClique.digit_budget
#print axioms MonotoneClique.budget_power
#print axioms MonotoneClique.wide_uniform
#print axioms MonotoneClique.wide_clique
#print axioms MonotoneClique.wide_half
#print axioms MonotoneClique.wide_graph
