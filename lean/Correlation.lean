import Model
import Sampling
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Orthogonal -/

section
variable {X I : Type} [Fintype X] {E : Finset I} {u : I → X → ℝ}

theorem avg_right (f : X → ℝ) (c : ℝ) : avg (fun x => f x*c) = avg f * c := by
  simp only [mul_comm _ c,avg_mul]

def dot (f g : X → ℝ) := avg (fun x => f x * g x)

structure Orthogonal (E : Finset I) (u : I → X → ℝ) : Prop where
  diag : ∀ i ∈ E, dot (u i) (u i) ≤ 1
  zero : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → dot (u i) (u j) = 0

def synthesis (E : Finset I) (u : I → X → ℝ) (c : I → ℝ) (x : X) :=
  ∑ i ∈ E, c i * u i x

theorem dot_comm (f g : X → ℝ) : dot f g = dot g f := by simp only [dot,mul_comm]

theorem dot_sum (E : Finset I) (u : I → X → ℝ) (c : I → ℝ) (f : X → ℝ) :
    dot f (synthesis E u c) = ∑ i ∈ E, c i * dot f (u i) := by
  simp only [dot,synthesis,mul_sum,mul_left_comm (f _)]
  rw [avg_sum E (fun x i => c i*(f x*u i x))]
  simp_rw [avg_mul]

theorem Orthogonal.coordinate (h : Orthogonal E u) (c : I → ℝ) {i : I} (hi : i ∈ E) :
    dot (synthesis E u c) (u i) = c i * dot (u i) (u i) := by
  rw [dot_comm,dot_sum,sum_eq_single_of_mem _ hi]
  intro j hj n
  rw [h.zero i hi j hj (Ne.symm n),mul_zero]

theorem Orthogonal.contract (h : Orthogonal E u) (c : I → ℝ) :
    dot (synthesis E u c) (synthesis E u c) ≤ ∑ i ∈ E, c i ^ 2 := by
  rw [dot_sum]
  apply sum_le_sum
  intro i hi
  rw [h.coordinate _ hi,← mul_assoc,← sq]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.diag _ hi)

theorem dot_bound (f g : X → ℝ) : 2*dot f g ≤ dot f f + dot g g := by
  unfold dot
  rw [← avg_mul,← avg_add]
  exact avg_mono fun i => by nlinarith [sq_nonneg (f i - g i)]

theorem Orthogonal.bessel (h : Orthogonal E u) (f : X → ℝ) :
    (∑ i ∈ E, (dot f (u i))^2) ≤ avg (fun x => f x ^ 2) := by
  let c (i : I) := dot f (u i)
  have a := dot_bound f (synthesis E u c)
  rw [dot_sum E u c f] at a
  have e : (∑ i ∈ E, c i * dot f (u i)) = ∑ i ∈ E, c i ^ 2 := by simp only [sq,c]
  rw [e] at a
  have t : dot f f = avg (fun x => f x ^ 2) := by simp [dot,sq]
  change (∑ i ∈ E, c i ^ 2) ≤ _
  linarith [h.contract c]

end

/-! ### Expansion -/

section
variable {V X : Type} [Fintype X] {S T : Finset V} {E : Family V}
    {u : Finset V → X → ℝ} {m : ℕ} {M : ℝ}

theorem split_cube {i : V} (hi : i ∉ S) (f : Finset V → ℝ) :
    ∑ T ∈ (insert i S).powerset, f T =
      (∑ T ∈ S.powerset, f T) + ∑ T ∈ S.powerset, f (insert i T) := by
  rw [powerset_insert,sum_union, sum_image]
  · intro U hU T hT e
    have a : i ∉ U := fun h => hi (mem_powerset.mp hU h)
    have b : i ∉ T := fun h => hi (mem_powerset.mp hT h)
    simpa [a,b] using congrArg (fun s : Finset V => s.erase i) e
  exact disjoint_left.mpr fun T t l => by
    obtain ⟨U,_,rfl⟩ := mem_image.mp l
    exact hi (mem_powerset.mp t (mem_insert_self _ _))

theorem expand_cube (S : Finset V) (b : Finset V → ℝ) {M : ℝ}
    (l : ∀ T, |b T| ≤ M) :
    ∃ c : Finset V → ℝ, (∀ T, |c T| ≤ (2:ℝ)^S.card * M) ∧
      ∀ C, b (S ∩ C) = ∑ T ∈ S.powerset, c T * flag (T ⊆ C) := by
  induction S using Finset.induction_on generalizing b M with
  | empty => exact ⟨fun _ => b ∅,by simpa using l ∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨c,u,v⟩ := ih (fun T => b T) l
    have n : 0 ≤ M := (abs_nonneg _).trans (l ∅)
    obtain ⟨d,w,z⟩ := ih (fun T => b (insert i T) - b T)
      (M:=2*M) (fun T => (abs_sub _ _).trans (by linarith [l (insert i T),l T]))
    let e (T : Finset V) := if i ∈ T then d (T.erase i) else c T
    refine ⟨e,?_,?_⟩
    · intro T
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      unfold e
      split
      · apply w
      exact (u _).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    intro C
    rw [split_cube hi]
    have a : (∑ T ∈ S.powerset, e T * flag (T ⊆ C)) = b (S ∩ C) := by
      rw [v C]
      apply sum_congr rfl
      intro T hT
      have t : i ∉ T := fun h => hi (mem_powerset.mp hT h)
      simp [e,t]
    have g : (∑ T ∈ S.powerset, e (insert i T) * flag (insert i T ⊆ C)) =
        (b (insert i (S ∩ C)) - b (S ∩ C)) * flag (i ∈ C) := by
      rw [z C,sum_mul]
      apply sum_congr rfl
      intro T hT
      have t : i ∉ T := fun h => hi (mem_powerset.mp hT h)
      simp [e,t,insert_subset_iff,flag_and,mul_comm,mul_assoc]
    rw [a,g]
    by_cases q : i ∈ C
    · have s : insert i S ∩ C = insert i (S ∩ C) := by ext; simp; grind
      rw [s,flag_yes q]; ring
    have s : insert i S ∩ C = S ∩ C := by ext; simp; grind
    rw [s,flag_no q]; ring

end

/-! ### Coefficient -/

section
variable {V X : Type} [Fintype X] {S T : Finset V} {E : Family V}
    {u : Finset V → X → ℝ} {m : ℕ} {M : ℝ}

def damp (f : X → ℝ) (C : X → Finset V) (T : Finset V) (x : X) :=
  f x * flag (T ⊆ C x)

def masked (u : Finset V → X → ℝ) (f : X → ℝ) (C : X → Finset V)
    (b : Finset V → Finset V → ℝ) (S : Finset V) (x : X) :=
  f x * u S x * b S (S ∩ C x)

theorem cube_card (h : S.card ≤ m) : (S.powerset.card : ℝ) ≤ (2:ℝ)^m := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) h

theorem coefficient (u : Finset V → X → ℝ) (f : X → ℝ) (C : X → Finset V)
    {b : Finset V → Finset V → ℝ} (l : S.card ≤ m) (h : ∀ T, |b S T| ≤ M) :
    (avg (masked u f C b S))^2 ≤ ((2:ℝ)^m)^3 * M^2 *
      ∑ T ∈ S.powerset, (dot (damp f C T) (u S))^2 := by
  obtain ⟨c,hc,hb⟩ := expand_cube S (b S) h
  let v (T : Finset V) := dot (damp f C T) (u S)
  have a (x : X) : masked u f C b S x =
      ∑ T ∈ S.powerset, c T * (damp f C T x * u S x) := by
    rw [masked,hb,mul_sum]
    apply sum_congr rfl
    intro T _
    unfold damp
    ring
  have r : avg (masked u f C b S) = ∑ T ∈ S.powerset, c T * v T := by
    rw [funext a,avg_sum S.powerset (fun x T => c T * (damp f C T x * u S x))]
    simp only [avg_mul,v,dot]
  have p : 0 ≤ M := (abs_nonneg _).trans (h ∅)
  have bnd : (∑ T ∈ S.powerset, c T ^ 2) ≤ ((2:ℝ)^m)^3*M^2 := by
    have y : ∀ T, c T ^ 2 ≤ ((2:ℝ)^m*M)^2 := by
      intro T
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hc _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l) p)) _
    refine (sum_le_sum (s:=S.powerset) (fun T _ => y T)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (cube_card l) (sq_nonneg _)).trans_eq (by ring)
  rw [r]
  exact (sum_mul_sq_le_sq_mul_sq S.powerset c v).trans
    (mul_le_mul_of_nonneg_right bnd (sum_nonneg fun _ _ => sq_nonneg _))

variable [Fintype V]

theorem damp_energy (f : X → ℝ) {C : X → Finset V} (h : ∀ x, (C x).card ≤ m) :
    (∑ T, avg (fun x => (damp f C T x)^2)) ≤ (2:ℝ)^m * avg (fun x => (f x)^2) := by
  rw [← avg_sum univ (fun x (T : Finset V) => (damp f C T x)^2),← avg_mul]
  apply avg_mono
  intro x
  rw [← sum_subset (subset_univ (C x).powerset)]
  · have e (T : Finset V) (t : T ∈ (C x).powerset) : damp f C T x ^ 2 = f x ^ 2 := by
      rw [damp,flag_yes (mem_powerset.mp t),mul_one]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cube_card (h x)) (sq_nonneg _)
  intro T _ t
  simp [damp,mt mem_powerset.mpr t]

end

/-! ### Adaptive -/

section
variable {V X : Type} [Fintype X] {S T : Finset V} {E : Family V}
    {u : Finset V → X → ℝ} {m : ℕ} {M : ℝ}

variable [Fintype V]

theorem Orthogonal.adaptive (o : Orthogonal E u)
    (sm : ∀ S ∈ E, S.card ≤ m) {f : X → ℝ} {C : X → Finset V}
    (hc : ∀ x, (C x).card ≤ m) {b : Finset V → Finset V → ℝ}
    (hh : ∀ S ∈ E, ∀ T, |b S T| ≤ M) {H : ℝ} (hf : avg (fun x => f x ^ 2) ≤ H^2) :
    (∑ S ∈ E, (avg (masked u f C b S))^2) ≤ (((2:ℝ)^m)^2 * M * H)^2 := by
  let P := (2:ℝ)^m
  let w (T S : Finset V) := (dot (damp f C T) (u S))^2
  have c (S : Finset V) (h : S ∈ E) :
      (avg (masked u f C b S))^2 ≤ P^3 * M^2 * ∑ T, w T S :=
    (coefficient u f C (sm S h) (hh S h)).trans
      (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity))
  have e : (∑ T, ∑ S ∈ E, w T S) ≤ P * H^2 :=
    (sum_le_sum (fun T _ => o.bessel (damp f C T))).trans
      ((damp_energy f hc).trans (mul_le_mul_of_nonneg_left hf (by positivity)))
  refine (sum_le_sum c).trans ?_
  rw [← mul_sum,sum_comm]
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by unfold P; ring)

variable {Y : Type} [Fintype Y]

def kernel (E : Family V) (a : Finset V → ℝ) (g : Finset V → X → ℝ)
    (h : Finset V → Y → ℝ) (p : X × Y) :=
  ∑ S ∈ E, a S * g S p.1 * h S p.2

omit [Fintype V] in
theorem avg_kernel {a : Finset V → ℝ} {g : Finset V → X → ℝ} {h : Finset V → Y → ℝ} :
    avg (kernel E a g h) = ∑ S ∈ E, a S * avg (g S) * avg (h S) := by
  unfold kernel
  rw [avg_sum E (fun (p : X × Y) S => a S * g S p.1 * h S p.2)]
  apply sum_congr rfl
  intro S _
  rw [avg_pair]
  simp only [avg_mul,avg_right]

omit [Fintype V] in
theorem bound_kernel {a : Finset V → ℝ} {g : Finset V → X → ℝ} {h : Finset V → Y → ℝ}
    {A B D : ℝ} (na : 0 ≤ A) (nb : 0 ≤ B) (nd : 0 ≤ D)
    (ha : ∀ S ∈ E, |a S| ≤ A)
    (hg : (∑ S ∈ E, (avg (g S))^2) ≤ B^2) (hh : (∑ S ∈ E, (avg (h S))^2) ≤ D^2) :
    avg (kernel E a g h) ≤ A*B*D := by
  rw [avg_kernel]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  refine (sum_mul_sq_le_sq_mul_sq E (fun S => a S * avg (g S))
    (fun S => avg (h S))).trans ?_
  rw [mul_pow (A*B),mul_pow A]
  apply mul_le_mul _ hh (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sq_nonneg A))
  rw [mul_sum]
  apply sum_le_sum
  intro S s
  rw [mul_pow,← sq_abs (a S)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha S s) _) (sq_nonneg _)

end

/-! ### Bands -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V}

def band (V : Type) [Fintype V] (m : ℕ) : Family V :=
  univ.filter fun S => S.card ≤ m

@[simp] theorem mem_band : S ∈ band V m ↔ S.card ≤ m := by simp [band]

def toggle (i : V) (S : Finset V) := if i ∈ S then S.erase i else insert i S

omit [Fintype V] in
@[simp] theorem toggle_twice (i : V) (S : Finset V) : toggle i (toggle i S) = S := by
  by_cases h : i ∈ S <;> simp [toggle,h]

omit [Fintype V] in
theorem toggle_ne (i : V) (S : Finset V) : toggle i S ≠ S := by
  intro h
  have e : i ∈ toggle i S ↔ i ∈ S := by rw [h]
  by_cases a : i ∈ S <;> simp [toggle,a] at e

def low (T : Finset V) (d : ℕ) : Family V := univ.filter fun S => (S \ T).card ≤ d

@[simp] theorem mem_low {d : ℕ} : S ∈ low T d ↔ (S \ T).card ≤ d := by simp [low]

theorem low_toggle {i : V} (h : i ∈ T) {d : ℕ} (e : S ∈ low T d) :
    toggle i S ∈ low T d := by
  have t : toggle i S \ T = S \ T := by
    ext j
    by_cases w : j = i
    · simp [w,h]
    by_cases q : i ∈ S <;> simp [toggle,q,w]
  rwa [mem_low,t,← mem_low]

theorem low_subset {d : ℕ} (a : T.card ≤ L) : low T d ⊆ band V (L+d) := by
  intro S h
  rw [mem_low] at h
  rw [mem_band]
  have := card_le_card (show S ∩ T ⊆ T from inter_subset_right)
  have := card_sdiff_add_card_inter S T
  omega

theorem cancel_low {i : V} (h : i ∈ T) {f : Finset V → ℝ}
    (pair : ∀ S, i ∉ S → f (insert i S) = -f S) (d : ℕ) :
    (∑ S ∈ low T d, f S) = 0 := by
  apply sum_involution (fun S _ => toggle i S) _
    (fun S _ _ => toggle_ne _ _) (fun _ u => low_toggle h u) (fun S _ => toggle_twice i S)
  intro S _
  by_cases q : i ∈ S
  · have a := pair (S.erase i) (notMem_erase _ _)
    rw [insert_erase q] at a
    rw [toggle,if_pos q,a,neg_add_cancel]
  rw [toggle,if_neg q,pair S q,add_neg_cancel]

def tailCut (d : ℕ) (S T : Finset V) := flag (d < S.card - T.card)

theorem cut_sum {i : V} (h : i ∈ T) (a : T.card ≤ L) {f : Finset V → ℝ}
    (pair : ∀ S, i ∉ S → f (insert i S) = -f S) (d : ℕ) :
    (∑ S ∈ band V (L+d), f S) =
      ∑ S ∈ band V (L+d), f S * tailCut d S (S ∩ T) := by
  have r (S : Finset V) : f S - f S * tailCut d S (S ∩ T) =
      if S ∈ low T d then f S else 0 := by
    rw [tailCut,← card_sdiff_of_subset (show S ∩ T ⊆ S from inter_subset_left),
      sdiff_inter_self_left]
    by_cases l : (S \ T).card ≤ d
    · simp [l,not_lt.mpr l]
    simp [l,lt_of_not_ge l]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [r]
  rw [sum_ite_mem,inter_eq_right.mpr (low_subset a),cancel_low h pair]

end

/-! ### Characters -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

def odds : ℝ := ((2^20-1)^2)/(2^21-1)
theorem odds_pos : 0 < odds := by norm_num [odds]
theorem odds_low : (1:ℝ) ≤ odds := by norm_num [odds]
theorem odds_high : odds ≤ 2^20 := by norm_num [odds]

def signBit (p : Prop) : ℝ := if p then 1 else -1
def rareBit (p : Prop) : ℝ := if p then 512 else -512 / odds

def signs (x : X → Bit V) (S : Finset V) (v : X) := ∏ i ∈ S, signBit (x v i)
def rare (y : Y → Bit V) (S : Finset V) (v : Y) := ∏ i ∈ S, rareBit (y v i)
def scale {V : Type} (S : Finset V) := rho (9*S.card)
def boost (L : ℕ) (_ T : Finset V) := odds^(min T.card L)
def unitFactor (_ _ : Finset V) : ℝ := 1

omit [Fintype V] in
theorem scale_step {i : V} (hi : i ∉ S) :
    scale (insert i S) = scale S * (1/512) := by
  simp only [scale,card_insert_of_notMem hi,mul_add,mul_one,rho_add]
  norm_num [rho]

omit [Fintype V] in
theorem boost_val (l : T.card ≤ L) : boost L S (S ∩ T) = odds^(S ∩ T).card := by
  rw [boost,min_eq_left ((card_le_card inter_subset_right).trans l)]

omit [Fintype V] in
theorem boost_bound (L : ℕ) (S T : Finset V) : |boost L S T| ≤ 2^(20*L) := by
  rw [boost,abs_of_pos (pow_pos odds_pos _),pow_mul]
  exact (pow_le_pow_left₀ odds_pos.le odds_high _).trans
    (pow_le_pow_right₀ (by norm_num) (min_le_right _ _))

def summand (x : X → Bit V) (y : Y → Bit V) (C : X → Finset V)
    (P : X → Prop) (Q : Y → Prop) (L : ℕ) (v : X) (w : Y) (S : Finset V) :=
  scale S * masked (signs x) (fun z => flag (P z)) C (boost L) S v *
    (flag (Q w) * rare y S w)

omit [Fintype V] [Fintype X] [Fintype Y] in
theorem pair_left {v : X} {w : Y} {i : V}
    (l : (C v).card ≤ L) (h : i ∈ C v) (a : x v i) (b : ¬y w i) (u : i ∉ S) :
    summand x y C P Q L v w (insert i S) = -summand x y C P Q L v w S := by
  simp only [summand,masked,signs,rare,scale_step u,boost_val l,prod_insert u,
    signBit,rareBit,if_pos a,if_neg b]
  rw [insert_inter_of_mem h,
    card_insert_of_notMem (show i ∉ S ∩ C v from fun e => u (mem_inter.mp e).1),pow_succ]
  have r := odds_pos
  field_simp

omit [Fintype V] [Fintype X] [Fintype Y] in
theorem pair_right {v : X} {w : Y} {i : V}
    (h : i ∉ C v) (a : ¬x v i) (b : y w i) (u : i ∉ S) :
    summand x y C P Q L v w (insert i S) = -summand x y C P Q L v w S := by
  simp only [summand,masked,signs,rare,scale_step u,boost,prod_insert u,
    signBit,rareBit,if_neg a,if_pos b,insert_inter_of_notMem h]
  ring

end

end MonotoneClique

#print axioms MonotoneClique.avg_right
#print axioms MonotoneClique.dot_comm
#print axioms MonotoneClique.dot_sum
#print axioms MonotoneClique.Orthogonal.coordinate
#print axioms MonotoneClique.Orthogonal.contract
#print axioms MonotoneClique.dot_bound
#print axioms MonotoneClique.Orthogonal.bessel
#print axioms MonotoneClique.split_cube
#print axioms MonotoneClique.expand_cube
#print axioms MonotoneClique.cube_card
#print axioms MonotoneClique.coefficient
#print axioms MonotoneClique.damp_energy
#print axioms MonotoneClique.Orthogonal.adaptive
#print axioms MonotoneClique.avg_kernel
#print axioms MonotoneClique.bound_kernel
#print axioms MonotoneClique.mem_band
#print axioms MonotoneClique.toggle_twice
#print axioms MonotoneClique.toggle_ne
#print axioms MonotoneClique.mem_low
#print axioms MonotoneClique.low_toggle
#print axioms MonotoneClique.low_subset
#print axioms MonotoneClique.cancel_low
#print axioms MonotoneClique.cut_sum
#print axioms MonotoneClique.odds_pos
#print axioms MonotoneClique.odds_low
#print axioms MonotoneClique.odds_high
#print axioms MonotoneClique.scale_step
#print axioms MonotoneClique.boost_val
#print axioms MonotoneClique.boost_bound
#print axioms MonotoneClique.pair_left
#print axioms MonotoneClique.pair_right
