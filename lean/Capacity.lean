import StepCost

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Step Capacity -/

section
variable {V E X Y : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {R k : ℕ}
    {G : Bit (Bit E)} {φ : Bit V → Bit E}

variable [Fintype E]
theorem Test.increment (p : Test x y R k) (g : Monotone G)
    (wire : ∀ e, query e ∘ φ ∈ source query)
    (neg : ∀ i, ¬G (φ (x i))) (pos : ∀ j, G (φ (y j))) :
    (k:ℝ)*R + occupied (φ ⊥) ≤ avg (fun i => occupied (φ (x i))) := by
  have lower := avg_lower (fun j => p.required_bits g wire neg (pos j))
  rw [avg_sum] at lower
  have bd (e : E) :
      (R:ℝ) * prob (fun j => deltaBit φ e (y j)) ≤ prob (fun i => deltaBit φ e (x i)) := by
    rcases read_delta wire e with l|⟨i,q⟩
    · have u (z : Bit V) : ¬deltaBit φ e z := fun h => h.2 (Eq.mp (l _) h.1)
      simp [prob,u]
    simpa only [deltaBit,q,Pi.bot_apply,Prop.bot_eq_false,not_false_eq_true,and_true]
      using p.marginal i
  rw [← le_sub_iff_add_le,← avg_const (X:=X) (occupied (φ ⊥)),← avg_sub]
  simp_rw [delta_sum wire]
  rw [avg_sum,mul_comm]
  refine (mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤ R)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => bd e

/-- A fresh literal test may be selected after every negative history.
Only a lower bound on the product of its parameters is common. -/
inductive TestTree {E : Type} (G : Bit (Bit E)) (L : ℕ) : Bit E → ℕ → Prop where
  | stop (b : Bit E) : TestTree G L b 0
  | more {V X Y : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      {x : X → Bit V} {y : Y → Bit V} {k R h : ℕ} {φ : Bit V → Bit E} {b : Bit E} :
      Test x y R k → L ≤ k*R → (∀ e, query e ∘ φ ∈ source query) → b ≤ φ ⊥ →
      (∀ i, ¬G (φ (x i))) → (∀ j, G (φ (y j))) →
      (∀ i, TestTree G L (φ (x i)) h) → TestTree G L b (h+1)

theorem TestTree.limit {L h : ℕ} {b : Bit E} (g : Monotone G) (t : TestTree G L b h) :
    (h:ℝ)*L + occupied b ≤ Fintype.card E := by
  induction t with
  | stop b =>
    rw [Nat.cast_zero,zero_mul,zero_add]
    exact (sum_le_sum (s:=univ) (fun e _ => flag_le (b e))).trans_eq (by simp)
  | @more V X Y _ _ _ _ _ x y k R h φ b p price w a z u _ ih =>
    have e := p.increment g w z u
    have q := avg_upper ih
    rw [avg_add,avg_const] at q
    have v : (L:ℝ) ≤ (k:ℝ)*R := by exact_mod_cast price
    have l : occupied b ≤ occupied (φ ⊥) := sum_le_sum (fun i _ => flag_mono (a i))
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [e,q,v,l]

theorem TestTree.capacity {L h : ℕ} {b : Bit E} (g : Monotone G) (t : TestTree G L b h) :
    h*L ≤ Fintype.card E := by
  have u : 0 ≤ occupied b := sum_nonneg fun _ _ => flag_nn _
  exact_mod_cast (le_add_of_nonneg_right u).trans (t.limit g)

end

/-! ### Step Process -/

section
variable {E : Type} {G : Bit (Bit E)}

/-- Expected total reward of a finite strategy. The strategy can randomize
at any history and stop independently on each outcome. At a test node,
the reward is at most kR and the negative index is sampled uniformly. -/
inductive TestProcess {E : Type} (G : Bit (Bit E)) : Bit E → ℝ → Prop where
  | stop (b : Bit E) : TestProcess G b 0
  | mix {I : Type} [Fintype I] {b : Bit E} (c : Coin I) {reward : I → ℝ} :
      (∀ i, TestProcess G b (reward i)) → TestProcess G b (c.mean reward)
  | sample {V X Y : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      {x : X → Bit V} {y : Y → Bit V} {k R : ℕ} {φ : Bit V → Bit E} {b : Bit E}
      {p : ℝ} {reward : X → ℝ} :
      Test x y R k → 0 ≤ p → p ≤ (k:ℝ)*R → (∀ e, query e ∘ φ ∈ source query) → b ≤ φ ⊥ →
      (∀ i, ¬G (φ (x i))) → (∀ j, G (φ (y j))) →
      (∀ i, TestProcess G (φ (x i)) (reward i)) → TestProcess G b (p + avg reward)

theorem TestProcess.limit [Fintype E] {b : Bit E} {v : ℝ} (g : Monotone G)
    (t : TestProcess G b v) : v + occupied b ≤ Fintype.card E := by
  induction t with
  | stop b =>
    rw [zero_add]
    exact (sum_le_sum (s:=univ) (fun e _ => flag_le (b e))).trans_eq (by simp)
  | @mix I _ b c reward _ ih =>
    have h := c.le (w:=fun _ => (Fintype.card E:ℝ)) ih
    rwa [c.add,c.const,c.const] at h
  | @sample V X Y _ _ _ _ _ x y k R φ b p reward test _ price w a z u _ ih =>
    have e := test.increment g w z u
    have q := avg_upper ih
    rw [avg_add] at q
    have l : occupied b ≤ occupied (φ ⊥) := sum_le_sum (fun i _ => flag_mono (a i))
    linarith only [e,q,price,l]

theorem TestTree.process {L h : ℕ} {b : Bit E} (t : TestTree G L b h) :
    TestProcess G b ((h:ℝ)*L) := by
  induction t with
  | stop b => simpa using TestProcess.stop (G:=G) b
  | @more V X Y _ _ _ _ _ x y k R h φ b test price w a z u _ ih =>
    have p : (L:ℝ) ≤ (k:ℝ)*R := by exact_mod_cast price
    have v := TestProcess.sample (G:=G) (reward:=fun _ => (h:ℝ)*L)
      test (Nat.cast_nonneg L) p w a z u ih
    rw [avg_const] at v
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact v

end

end MonotoneClique

#print axioms MonotoneClique.Test.increment
#print axioms MonotoneClique.TestTree.limit
#print axioms MonotoneClique.TestTree.capacity
#print axioms MonotoneClique.TestProcess.limit
#print axioms MonotoneClique.TestTree.process
