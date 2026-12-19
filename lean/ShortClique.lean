import ShortScale
import CompactTests
import BranchBound

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Short Bound -/

section
variable {a d b g n j k s m w r K l t h Q L : ℕ}

theorem measured_packing (hj : 2^64 ≤ j)
    (lo : 36*shortRows j ≤ K) (hi : compactRoom j + K ≤ n)
    : ∃ B, TestTree (Clique (Fin n) 2 K) (testPrice (2^(2*j))) ⊥ B ∧
      (n-K)^2 ≤ 2^113*(B*(2^(2*j))^2) ∧
      ∀ {s r m Q}, RankedCoins entry (Clique (Fin n) 2 K) s r m Q →
        s ≤ 2^(2^(2*j)) → r ≤ 2^(2*j) → m ≤ (2^(2*j))^16 →
        B*(2^(2*j))^2 ≤ mixedFactor*(2^Q*((2^(2*j))^2+m)) := by
  let I := Fin (shortRows j)
  have f : Fintype.card I = shortRows j := Fintype.card_fin _
  have i : Nonempty I := Fintype.card_pos_iff.mp (by rw [f];unfold shortRows;positivity)
  obtain ⟨D,M,_,_,r',a,e,p,b,c⟩ := short_batches hj f
  obtain ⟨g,q,t⟩ := short_room c hi
  have u1 : 2 ≤ 2^(2*j) := (show 2 ≤ 2^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have w1 : 2*2^(2*j) = 2^(2*j+1) := by rw [pow_succ,mul_comm]
  have w2 : forceRate (2^(2*j)) * 2^24 ≤ 2^(2*(j+42)) := by
    unfold forceRate
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have wide : 2^256 ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨z,y⟩ := compact_placement (K:=K) (G:=Fin g) (W:=Fin n) (L:=bundleSize j) u1 wide w1 w2 (by omega) f
    a e (by rw [f];exact short_slots j) (by rw [f];exact lo)
    (by rw [p,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin];exact t)
  rw [Fintype.card_fin] at z y
  refine ⟨_,z,?_,@y⟩
  have h := grid_wire_price (j:=j) b q (w:=4)
    (m:=Fintype.card M*g^2*(2^(2*j))^2) (le_of_eq (by ring))
  simpa only [show (2:ℕ)^113 = 2^111*4 from rfl,mul_assoc] using h

theorem clique_capacity (hj : 2^64 ≤ j)
    (lo : 36*shortRows j ≤ K) (hi : compactRoom j + K ≤ n) :
    ∃ B, TestTree (Clique (Fin n) 2 K) (testPrice (2^(2*j))) ⊥ B ∧
      (n-K)^2 ≤ 2^52*(B*testPrice (2^(2*j))) ∧
      ∀ h, TestTree (Clique (Fin n) 2 K) (testPrice (2^(2*j))) ⊥ h →
        h*testPrice (2^(2*j)) ≤ Fintype.card (Edge (Fin n) 2) := by
  obtain ⟨B,t,c,_⟩ := measured_packing hj lo hi
  refine ⟨B,t,c.trans_eq ?_,fun _ u => u.capacity ?_⟩
  · unfold testPrice forceRate
    ring
  rintro x y w ⟨S,v,g⟩
  exact ⟨S,v,fun e a => w e (g e a)⟩

theorem short_graph (hj : 2^64 ≤ j)
    (lo : 36*shortRows j ≤ K) (hi : compactRoom j + K ≤ n)
    (z : RankedCoins entry (Clique (Fin n) 2 K) s r m Q)
    (sb : s ≤ 2^(2^(2*j))) (mb : r ≤ 2^(2*j)) (mp : m ≤ (2^(2*j))^16) :
    (n-K)^2 ≤ 2^113*(mixedFactor*(2^Q*((2^(2*j))^2+m))) := by
  obtain ⟨_,_,t,h⟩ := measured_packing hj lo hi
  exact t.trans (Nat.mul_le_mul_left _ (h z sb mb mp))

theorem short_branches (hj : 2^64 ≤ j)
    (lo : 36*shortRows j ≤ K) (hi : compactRoom j + K ≤ n)
    (z : AdaptiveCoins entry (Clique (Fin n) 2 K) s r m Q)
    (hr : 2 ≤ r) (sb : s+Q ≤ 2^(2^(2*j))) (mb : r ≤ 2^(2*j)) (mp : m ≤ (2^(2*j))^16) :
    (n-K)^2 ≤ 2^113*(mixedFactor*(2^Q*((2^(2*j))^2+m))) :=
  short_graph hj lo hi (z.ranked hr) sb mb mp

/-- Negations for small cliques, with no arbitrary Boolean gates. -/
theorem short_inverters (hj : 2^64 ≤ j)
    (lo : 36*shortRows j ≤ K) (hi : compactRoom j + K ≤ n)
    (z : InverterCoins entry (Clique (Fin n) 2 K) s r 0 Q)
    (hr : 2 ≤ r) (sb : s+Q ≤ 2^(2^(2*j))) (mb : r ≤ 2^(2*j)) :
    (n-K)^2 ≤ 2^113*(mixedFactor*(2^Q*(2^(2*j))^2)) := by
  simpa only [Nat.add_zero] using short_branches hj lo hi z.adaptive hr sb mb (Nat.zero_le _)

end

end MonotoneClique

#print axioms MonotoneClique.measured_packing
#print axioms MonotoneClique.clique_capacity
#print axioms MonotoneClique.short_graph
#print axioms MonotoneClique.short_branches
#print axioms MonotoneClique.short_inverters
