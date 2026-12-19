import TraceCounting

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Circuit Limit -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]

theorem sim_cost (u : s ≤ 2^(2*k)) : (s:ℝ)*rho (4*k) ≤ rho (2*k) := by
  have l : (s:ℝ) ≤ 2^(2*k) := by exact_mod_cast u
  refine (mul_le_mul_of_nonneg_right l (rho_pos _).le).trans_eq ?_
  rw [show 4*k = 2*k+2*k by omega,rho_add,← mul_assoc,rho_cancel,one_mul]

/-- Each positive input has a certificate H. Every check whose scope is
contained in H must accept. No negative input can satisfy all checks of H.
The checks may be computed by any one shared monotone circuit. -/
theorem Test.circuit_limit (p : Test x y R k) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (small : Fintype.card E ≤ 2^(2*w)) (locality : ∀ e, (scope e).card ≤ d)
    {checks : E → Bit (Bit V)} (h : Builds (source query) (Set.range checks) s 0)
    (budget : s ≤ 2^(2*k))
    (pos : ∀ j e, scope e ⊆ H j → checks e (y j))
    (neg : ∀ j i, ¬(∀ e, scope e ⊆ H j → checks e (x i))) :
    (d*k)^d * R ≤ (2^32*w) * (4*(Fintype.card W+d*k))^d := by
  obtain ⟨_,a,_,r,f,b,z⟩ := h
  obtain ⟨P,N,pP,pN,t⟩ := r.approx p (by omega)
  have c := sim_cost (b.trans budget)
  have j := p.pos
  have mass : prob P ≤ 1/2 := (pP.trans c).trans ((rho_antitone
    (show 1 ≤ 2*k by omega)).trans_eq (by norm_num [rho]))
  choose C width yes no using (fun e => t (checks e) (f ⟨e,rfl⟩))
  refine scope_limit (trace_bound (H:=H) p g u m width locality ?_ ?_
    (half_mass P mass)) (by omega)
  · exact fun j v e a => yes e j (mem_filter.mp v).2 (pos _ _ a)
  intro j _ S l
  apply find_problem p.orth p.pos g small l N (pN.trans c)
  exact fun i h t => neg j i fun e b => no e i h (t e b)

theorem Test.monotone_clique_limit {K : ℕ} {π : Bit V → Graph W d}
    (p : Test x y R k) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (small : Fintype.card (Edge W d) ≤ 2^(2*w))
    (computes : Builds (source query) (Set.range (fun E => entry E ∘ π)) s 0)
    (budget : s ≤ 2^(2*k))
    (pos : ∀ j, Clique W d K (π (y j))) (neg : ∀ i, ¬Clique W d K (π (x i))) :
    (d*k)^d * R ≤ (2^32*w) * (4*(Fintype.card W+d*k))^d := by
  choose H size good using pos
  refine p.circuit_limit (scope:=fun E : Edge W d => E.val) (H:=H) g u m small
    (fun e => e.property.le) computes budget (fun j e h => good j e h) ?_
  exact fun j i h => neg i ⟨H j,size j,h⟩

end

/-! ### Graph Limit -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]

theorem edge_count (W : Type) [Fintype W] (d : ℕ) :
    Fintype.card (Edge W d) ≤ Fintype.card W ^ d := by
  have e : Fintype.card (Edge W d) = (Fintype.card W).choose d := by
    rw [← card_univ (α:=W),← card_powersetCard]
    unfold Edge
    rw [Fintype.card_subtype]
    congr 1
    ext
    simp
  rw [e]
  have t := Nat.descFactorial_le_pow (Fintype.card W) d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at t
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans t

theorem log_small (p : 64 ≤ k) : 4*(2*(Nat.log 2 k+1)) ≤ k := by
  have a (j : ℕ) (g : 6 ≤ j) : 4*(2*(j+1)) ≤ 2^j := by
    induction j, g using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have c : 6 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) p
  exact (a _ c).trans (Nat.pow_log_le_self _ (by omega))

theorem graph_estimate {n : ℕ} (q : 2^35*(2*k) ≤ R) (l : 4*w ≤ k)
    (e : (2*k)^2 * R ≤ 2^32*w * (4*(n+2*k))^2) : k^3 ≤ w*n^2 := by
  have b := (Nat.mul_le_mul_left ((2*k)^2) q).trans e
  have u := Nat.mul_le_mul_right (k^2) l
  have z := mul_nonneg (Int.natCast_nonneg w) (sq_nonneg ((n:ℤ)-2*k))
  zify at b u ⊢
  linarith only [b,u,z]

/-- The exponent barrier for general monotone circuit substitutions. -/
theorem Test.graph_circuit_limit {K : ℕ} {π : Bit V → Graph W 2}
    (p : Test x y R k) (h : 64 ≤ k)
    (computes : Builds (source query) (Set.range (fun E => entry E ∘ π)) s 0)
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
    exact graph_estimate p.large a
      (p.monotone_clique_limit (by omega) (by omega) t e computes budget pos neg)
  have l : k^3 ≤ (k^2)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact (l.trans (Nat.pow_le_pow_left (le_of_not_ge i) _)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

end

/-! ### Bottleneck -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]

theorem summary_estimate {n : ℕ} (q : 2^35*(2*k) ≤ R) (l : w ≤ k)
    (e : (1*k)^1 * R ≤ 2^32*w * (4*(n+1*k))^1) : k^2 ≤ w*n := by
  have a := (Nat.mul_le_mul_left ((1*k)^1) q).trans e
  have b := Nat.mul_le_mul_right k l
  linarith only [a,b,Nat.zero_le (k^2)]

/-- No restriction on the final monotone gate, including its description length. -/
theorem Test.bottleneck (p : Test x y R k)
    {signals : E → Bit (Bit V)} (built : Builds (source query) (Set.range signals) s 0)
    (budget : s ≤ 2^(2*k)) {post : Bit (Bit E)} (mono : Monotone post)
    (pos : ∀ j, post (fun e => signals e (y j)))
    (neg : ∀ i, ¬post (fun e => signals e (x i))) :
    k^2 ≤ (Nat.log 2 k+1)*Fintype.card E := by
  have kp := p.pos
  let w := Nat.log 2 k+1
  have l : w ≤ k := Nat.log_lt_self _ (by omega)
  have m : k < 2^w := Nat.lt_pow_succ_log_self (by decide) k
  by_cases a : Fintype.card E ≤ k^2
  · have t : Fintype.card E ≤ 2^(2*w) := by
      rw [mul_comm,pow_mul]
      exact a.trans (Nat.pow_le_pow_left m.le _)
    let H (j : Y) := univ.filter fun e => signals e (y j)
    refine summary_estimate p.large l
      (p.circuit_limit (H:=H) (scope:=fun e => {e}) (by omega) l m t (by simp)
        built budget ?_ ?_)
    · intro j e h
      exact (mem_filter.mp (h (mem_singleton_self _))).2
    intro j i h
    apply neg i
    refine mono (a:=fun e => signals e (y j)) ?_ (pos j)
    intro e z
    exact h e (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,z⟩))
  exact (le_of_not_ge a).trans (Nat.le_mul_of_pos_left _ (by positivity))

end

end MonotoneClique

#print axioms MonotoneClique.sim_cost
#print axioms MonotoneClique.Test.circuit_limit
#print axioms MonotoneClique.Test.monotone_clique_limit
#print axioms MonotoneClique.edge_count
#print axioms MonotoneClique.log_small
#print axioms MonotoneClique.graph_estimate
#print axioms MonotoneClique.Test.graph_circuit_limit
#print axioms MonotoneClique.summary_estimate
#print axioms MonotoneClique.Test.bottleneck
