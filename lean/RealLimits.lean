import Limits
import MixedModel
import WideCircuits

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Real Ceiling -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]


theorem Test.real_limit (p : Test x y R k) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (small : Fintype.card E ≤ 2^(2*w)) (locality : ∀ e, (scope e).card ≤ d)
    {checks : E → Bit (Bit V)} {M : Set (Bit V → ℝ)}
    (h : WideRun k (inputsReal query) M s) (reads : ∀ e, tells M (checks e))
    (budget : s ≤ 2^(2*k))
    (pos : ∀ j e, scope e ⊆ H j → checks e (y j))
    (neg : ∀ j i, ¬(∀ e, scope e ⊆ H j → checks e (x i))) :
    (d*k)^d * R ≤ (2^32*w) * (4*(Fintype.card W+d*k))^d := by
  obtain ⟨P,N,pP,pN,t⟩ := h.approx p (by have := p.large;omega)
  have c := sim_cost budget
  have j := p.pos
  have mass : prob P ≤ 1/2 := (pP.trans c).trans ((rho_antitone
    (show 1 ≤ 2*k by omega)).trans_eq (by norm_num [rho]))
  have cover (e : E) : ∃ F, Short k F ∧
      (∀ i, ¬P i → checks e (y i) → seen F (y i)) ∧
      (∀ i, ¬N i → seen F (x i) → checks e (x i)) := by
    obtain ⟨g,d,a,b⟩ := reads e
    obtain ⟨h,l,v,q⟩ := t g d
    obtain ⟨F,w,u⟩ := l.cut a
    exact ⟨F,w,fun i hi z => (u _).mpr (((b _).mp z).trans (v _ hi)),
      fun i hi z => (b _).mpr (((u _).mp z).trans (q _ hi).1)⟩
  choose C width yes no using cover
  refine scope_limit (trace_bound (H:=H) p g u m width locality ?_ ?_
    (half_mass P mass)) (by omega)
  · exact fun j v e a => yes e j (mem_filter.mp v).2 (pos _ _ a)
  intro j _ S l
  apply find_problem p.orth p.pos g small l N (pN.trans c)
  exact fun i h t => neg j i fun e b => no e i h (t e b)

theorem Test.graph_real_limit {K : ℕ} {π : Bit V → Graph W 2}
    (p : Test x y R k) (h : 64 ≤ k)
    {M : Set (Bit V → ℝ)} (computes : WideRun k (inputsReal query) M s)
    (reads : ∀ e, tells M (entry e ∘ π))
    (budget : s ≤ 2^(2*k))
    (pos : ∀ j, Clique W 2 K (π (y j))) (neg : ∀ i, ¬Clique W 2 K (π (x i))) :
    k^3 ≤ 2*(Nat.log 2 k+1)*(Fintype.card W)^2 := by
  let w := 2*(Nat.log 2 k+1)
  have a : 4*w ≤ k := log_small h
  have b : k < 2^(Nat.log 2 k+1) := Nat.lt_pow_succ_log_self (by decide) k
  have t : k < 2^w := b.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  by_cases i : Fintype.card W ≤ k^2
  · have e : Fintype.card (Edge W 2) ≤ 2^(2*w) := by
      refine (edge_count W 2).trans ?_
      rw [mul_comm 2 w,pow_mul]
      apply Nat.pow_le_pow_left
      unfold w
      rw [mul_comm,pow_mul]
      exact i.trans (Nat.pow_le_pow_left b.le _)
    choose H size good using pos
    refine graph_estimate p.large a
      (p.real_limit (scope:=fun E : Edge W 2 => E.val) (H:=H)
        (by omega) (by omega) t e (fun u => u.property.le) computes reads budget
        (fun j i v => good j i v) ?_)
    exact fun j i v => neg i ⟨H j,size j,v⟩
  have l : k^3 ≤ (k^2)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact (l.trans (Nat.pow_le_pow_left (le_of_not_ge i) _)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

end

end MonotoneClique

#print axioms MonotoneClique.Test.real_limit
#print axioms MonotoneClique.Test.graph_real_limit
