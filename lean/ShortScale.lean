import Compact
import Enhanced

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Compact Space -/

section
variable {a d b g n j k s m w r K l t h Q L : ℕ}

def shortRows (j : ℕ) := 2^14*2^(2*j+1)

def bundleSize (j : ℕ) := 2^18*(2*(j+42))^6

def panelVertices (j : ℕ) := allowance 2 (2*j+1) (j+42)

def sideLength (j : ℕ) := (2^16)^(2*j+16)

def compactRoom (j : ℕ) := 16*sideLength j*2^(j+42) +
  2*(sideLength j)^2*(shortRows j*(panelVertices j+1)^(bundleSize j)+(2*(16*shortRows j)+1))

theorem short_slots (j : ℕ) : required 2 (2*j+1) (j+42) ≤ shortRows j * bundleSize j := by
  refine (price_bound _ (by omega : 2*j+1+60 ≤ 2*(j+42))).trans_eq ?_
  unfold shortRows bundleSize
  ring

theorem short_room (t : b ≤ (sideLength j)^2) (u : compactRoom j + K ≤ n) :
    ∃ g, n-K ≤ 32*sideLength j*g*2^(j+42) ∧
      packCost (panelVertices j) b (sideLength j) g (2^(j+42)) (shortRows j) (bundleSize j) + K ≤ n := by
  unfold compactRoom at u
  have i : 0 < sideLength j := by unfold sideLength;positivity
  obtain ⟨g,_,y,q⟩ := choose_groups (sideLength j) (2^(j+42)) (n:=n-K)
    i (by positivity) (by omega)
  refine ⟨g,q,?_⟩
  unfold packCost
  have h := Nat.mul_le_mul_right (shortRows j*(panelVertices j+1)^(bundleSize j)+(2*(16*shortRows j)+1)) t
  rw [mul_assoc 2 ((sideLength j)^2)] at u
  have eq : 16*sideLength j*g*2^(j+42) = 8*(2*sideLength j*g*2^(j+42)) := by ring
  omega

theorem short_batches {I : Type} [Fintype I] [Nonempty I] (hj : 2^64 ≤ j)
    (f : Fintype.card I = shortRows j) :
    ∃ (D M : Type) (_ : Fintype D) (_ : Fintype M)
      (r : Batches M I D) (a : D → Fin (16*Fintype.card I)),
    r.colored a ∧ Fintype.card D = sideLength j ∧
    (sideLength j)^2 ≤ 4*(4*Fintype.card M)*shortRows j ∧ Fintype.card M ≤ (sideLength j)^2 := by
  have u : 2*(2^16)^4 ≤ 2*j+16 := by omega
  have x : Fintype.card (Fin 2 × I) * 256^(2*j+16) ≤ (2^16)^(2*j+16) := by
    rw [Fintype.card_prod,Fintype.card_fin,f]
    unfold shortRows
    rw [show 256 = (2:ℕ)^8 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨M,_,⟨r⟩,b,c⟩ := grid_batches u x
  have p : Fintype.card (Grid (2^16) (2*j+16)) = sideLength j := by
    simp only [Grid,Fintype.card_fun,Fintype.card_fin,sideLength]
  rw [p,Fintype.card_prod,Fintype.card_fin] at b c
  obtain ⟨N,_,l,a,e,g,h⟩ := r.color_many (I:=I) (C:=Fin (16*Fintype.card I))
    (by rw [Fintype.card_prod,Fintype.card_fin]) (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega)
  refine ⟨_,N,_,_,l,a,e,p,?_,h.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans c)⟩
  refine b.trans ?_
  rw [← f]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 g)).trans_eq (by ring)

end

end MonotoneClique

#print axioms MonotoneClique.short_slots
#print axioms MonotoneClique.short_room
#print axioms MonotoneClique.short_batches
