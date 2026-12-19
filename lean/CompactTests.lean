import Encoding
import Compact
import DirectSum
import TestPacking

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Compact Verifier -/

section
variable {F I W M D G : Type} [Field F] [Algebra F₂ F] [Fintype F]
    [Fintype I] [Fintype W] {k n s K l h r t j w m : ℕ}
variable [CharP F 2] [Fintype M] [Fintype D] [Fintype G]

theorem compact_verifier (e : Module.Basis (Address 2 l) F₂ F) (g : I ↪ Symbol 2 l)
    (many : 2^(h+3) ≤ Fintype.card F) (rows : Fintype.card I ≤ 2^h)
    (bound : 2*Fintype.card I+r ≤ 2^(h+2)) (d : Fin (2*Fintype.card I+r) → F) (b : Fin r → F)
    (z : 0 < Fintype.card I) {r' : Batches M I D} {L : ℕ}
    (a : D → Fin (16*Fintype.card I)) (b' : r'.colored a)
    (u : slots 2 (Fintype.card I) r h l ≤ Fintype.card I * L) (cost : 36*Fintype.card I ≤ K)
    (v : packCost (room 2 (Fintype.card I) r h l) (Fintype.card M) (Fintype.card D)
      (Fintype.card G) (2^l) (Fintype.card I) L + K ≤ Fintype.card W)
    : Projects query (copies (Code M G) (Feasible (labels (Fintype.card I) r (encode e g) d) b)) entry (Clique W 2 K) := by
  have := Fintype.card_pos_iff.mp z
  rw [← certificate_spec e]
  have check := quick_verifier many rows bound d b e (Panel.fixed (board I (Chunk l)
    (Fin (2*Fintype.card I) × Address 2 l) 2)) (encode_lights e g) (proposal_lights e)
  simp only [address_card] at check
  refine pack_reduction (l:=L) b' check (fun i s => ⟨_,read_index i s⟩) (Fintype.card_fin _) ?_ cost ?_
  · simpa only [slots,Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul] using u
  simpa only [room,Stone,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul,
    chunk_card,show Fintype.card F₂ = 2 from ZMod.card _] using v

end

/-! ### Compact Lower -/

section
variable {k j w l K s r m d L : ℕ}

def testPrice (k : ℕ) := (2*k)*forceRate k

theorem compact_placement {I M D G W : Type} [Fintype W] [Fintype I] [Nonempty I]
    [Fintype M] [Fintype D] [Fintype G]
    (hw : 2 ≤ k) (kp : 2^256 ≤ k) (scale : 2*k = 2^j)
    (digits : forceRate k * 2^24 ≤ 2^(2*l)) (many : j+60 ≤ 2*l)
    (rows : Fintype.card I = 2^14*2^j)
    {b : Batches M I D} (a' : D → Fin (16*Fintype.card I)) (color : b.colored a')
    (u : required 2 j l ≤ Fintype.card I * L) (cost : 36*Fintype.card I ≤ K)
    (t : packCost (allowance 2 j l) (Fintype.card M) (Fintype.card D)
      (Fintype.card G) (2^l) (Fintype.card I) L + K ≤ Fintype.card W)
    : TestTree (Clique W 2 K) (testPrice k) ⊥ (Fintype.card M * Fintype.card G ^ 2) ∧
    ∀ {s r m d}, RankedCoins entry (Clique W 2 K) s r m d → s ≤ 2^k → r ≤ k → m ≤ k^16 →
    Fintype.card M * Fintype.card G ^ 2 * k^2 ≤ mixedFactor*(2^d*(k^2+m)) := by
  obtain ⟨E,fE,addr,fE',ch,⟨e⟩,f⟩ := scalar_exists 2 l (by omega)
  have a : Fintype.card I = 2^(j+14) := by rw [rows,pow_add 2 j 14,mul_comm]
  have v : 2^60*(2*k) ≤ Fintype.card (Symbol 2 l) := by
    rw [symbol_count,scale,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(j+14+3) ≤ Fintype.card E := by
    rw [f,symbol_count,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨φ,hφ⟩ := basis_vector e (by rw [address_card];omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Symbol 2 l) by omega)
  have i : Fintype.card I = 2^14*(2*k) := by rw [scale,rows]
  rw [← symbol_count] at digits
  have l1 := scale_lists (show 2 ≤ 2*k by omega) i (r:=2^10*2^j) (by rw [scale]) v f
  obtain ⟨d,c,_,_,_,_,_,_,x,x',o,pos,neg⟩ := (labels_free _ _ (encode_inj e g)).test_at
    (by unfold forceRate;omega) digits l1 (fieldParity _ φ hφ)
  have h : Window x x' k := ⟨o,hw⟩
  have pr := compact_verifier (G:=G) e g y a.le (r:=2^10*2^j) (by
    rw [pow_add 2 (j+14) 2,← a,rows]
    omega) d c (Fintype.card_pos) a' color (L:=L) (K:=K) (W:=W)
    (by rw [rows] at u ⊢; exact u) cost (by rw [rows] at t ⊢;exact t)
  constructor
  · have y := Test.tree (G:=Clique W 2 K) o pos (fun i v => neg i (feasible_implies v)) (by
      rintro ⟨j,g,_⟩
      exact g (Classical.arbitrary I)) pr
    simpa only [testPrice,Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using y
  intro s r m q z sb mb mp
  have o := h.funded_via kp pr z pos (fun i v => neg i (feasible_implies v)) (by
    rintro ⟨j,g,_⟩
    exact g (Classical.arbitrary I)) sb mb mp
  simpa only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using o

end

end MonotoneClique

#print axioms MonotoneClique.compact_verifier
#print axioms MonotoneClique.compact_placement
