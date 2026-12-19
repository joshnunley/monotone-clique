import LiteralBound

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Step Cost Raw -/

section
variable {V E X Y : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {R k : ℕ}
    {G : Bit (Bit E)} {φ : Bit V → Bit E}

omit [Nonempty Y] in
theorem Test.marginal (p : Test x y R k) (v : V) :
    (R:ℝ)*prob (fun j => y j v) ≤ prob (fun i => x i v) := by
  have kp := p.pos
  have h : avg (fun i => signBit (x i v)) = 0 := by
    have t := p.orth.zero {v} (mem_band.mpr (by simp;omega)) ∅
      (mem_band.mpr (by simp)) (by simp)
    simpa only [dot,signs,prod_singleton,prod_empty,mul_one] using t
  have e (i) : signBit (x i v) = 2*flag (x i v)-1 := by
    by_cases u : x i v <;> norm_num [signBit,u]
  simp_rw [e] at h
  rw [avg_sub,avg_mul,avg_const] at h
  have b := p.spread {v} (by simp;omega)
  simp only [card_singleton,pow_one,holds,mem_singleton,forall_eq,mul_one] at b
  unfold prob
  rw [show rho 24 = 1/16777216 by norm_num [rho]] at b
  linarith

def deltaBit (φ : Bit V → Bit E) (e : E) (u : Bit V) := φ u e ∧ ¬φ ⊥ e

omit [Fintype V] [Fintype Y] [Nonempty Y] [Fintype X] [Nonempty X] in
theorem read_delta (wire : ∀ e, query e ∘ φ ∈ source query) (e : E) :
    (∀ u, φ u e = φ ⊥ e) ∨ ∃ i, ∀ u, φ u e = u i := by
  rcases wire e with ⟨i,g⟩|g
  · exact .inr ⟨i,fun u => (congrFun g u).symm⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at g
  left
  rcases g with t|t <;> exact fun u => (congrFun t u).trans (congrFun t ⊥).symm

variable [Fintype E]

def occupied (a : Bit E) : ℝ := ∑ e, flag (a e)

omit [Fintype V] [Fintype Y] [Nonempty Y] [Fintype X] [Nonempty X] in
theorem delta_sum (wire : ∀ e, query e ∘ φ ∈ source query) (u : Bit V) :
    occupied (φ u) - occupied (φ ⊥) = ∑ e, flag (deltaBit φ e u) := by
  unfold occupied
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases read_delta wire e with l|⟨i,h⟩
  · simp [deltaBit,l u]
  simp [deltaBit,h]

omit [Nonempty Y] in
theorem Test.required_bits (p : Test x y R k) (g : Monotone G)
    (wire : ∀ e, query e ∘ φ ∈ source query)
    (neg : ∀ i, ¬G (φ (x i))) {z : Bit V} (pos : G (φ z)) :
    (k:ℝ) ≤ ∑ e, flag (deltaBit φ e z) := by
  let S := univ.filter fun e => deltaBit φ e z
  suffices k ≤ S.card by rw [count_flags];exact_mod_cast this
  by_contra! t
  have h (e : S) : ∃ v, (∀ u, φ u e = u v) := by
    rcases read_delta wire e with l|b
    · obtain ⟨_,a,n⟩ := mem_filter.mp e.property
      exact (n (Eq.mp (l z) a)).elim
    exact b
  choose v q using h
  obtain ⟨i,b⟩ := covers_of_orthogonal p.orth (univ.image v)
    (by have a := card_image_le (s:=univ) (f:=v);rw [card_univ,Fintype.card_coe] at a;omega)
  apply neg i
  refine g (a:=φ z) ?_ pos
  intro e a
  by_cases u : φ ⊥ e
  · rcases read_delta wire e with l|⟨j,d⟩
    · exact Eq.mpr (l _) u
    exact False.elim (Eq.mp (d ⊥) u)
  let y : S := ⟨e,mem_filter.mpr ⟨mem_univ _,a,u⟩⟩
  exact Eq.mpr (q y _) (b _ (mem_image_of_mem v (mem_univ y)))

end

end MonotoneClique

#print axioms MonotoneClique.Test.marginal
#print axioms MonotoneClique.read_delta
#print axioms MonotoneClique.delta_sum
#print axioms MonotoneClique.Test.required_bits
