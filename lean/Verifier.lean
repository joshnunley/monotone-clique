import AdditiveFFT
import Polynomials
import Certificates
import Labels
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Quick Tree -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable [CharP F 2] [Fintype F] [Nonempty Ω] {h : ℕ}

def treeCost (h : ℕ) := 2^h*128*(h+3)^3

theorem tree_step (h : ℕ) : treeCost h + treeCost h +
    (fftCost (h+2) + fftCost (h+2) + (2*2^h+1) + fftCost (h+2)) ≤ treeCost (h+1) := by
  simp only [treeCost,fftCost,pow_add 2 h]
  have a : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  linarith only [a,Nat.zero_le (2^h*h),Nat.zero_le (2^h*h^2)]

theorem quick_tree (many : 2^(h+1) ≤ Fintype.card F) :
    Tree F Ω I (2^h) (treeCost h) := by
  induction h with
  | zero => exact tree_one.more (by decide)
  | succ h ih =>
    have z : 0 < 2^h := by positivity
    have l : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; omega
    have u := ih ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans many)
    have w : Times F Ω (2^(h+1)) (fftCost (h+2)) := fft_product many
    rw [pow_succ' 2 h]
    exact (u.pair (w.loosen l le_rfl)).more (tree_step h)

end

/-! ### Quick Verify -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {r : ℕ}
variable [Fintype I] {a : I → Ω → F} {v : Fin m → Ω → F}
variable {h : ℕ} {D : Type} [Fintype D] [Algebra F₂ F] {P : Pool Ω}
variable [CharP F 2] [Fintype F] [Nonempty Ω]

def quickRaw (h : ℕ) := treeCost h + 2*fftCost (h+3)

def quickCheck (h m r w : ℕ) := quickRaw h * gateCost w + ((m+r)*(w*6+1)+1)

omit [Algebra F₂ F] in
theorem quick_arithmetic (many : 2^(h+3) ≤ Fintype.card F) (rows : Fintype.card I ≤ 2^h)
    (bound : m+r ≤ 2^(h+2)) (d : Fin (m+r) → F)
    (u : ∀ i, a i ∈ A) (g : ∀ i, v i ∈ A) :
    ∃ p q, Fraction m (2^h) (∑ i, geometric m (a i)) p q ∧
      Steps A (taps (q * fromVec v) ∪ taps p ∪ taps (fromVec v * revPoly Ω d)) (quickRaw h) := by
  obtain ⟨p,q,z,y⟩ := quick_tree (h:=h) ((Nat.pow_le_pow_right (by decide) (by omega)).trans many) m a A univ (by rw [card_univ]; exact rows) u
  have w : Times F Ω (2^(h+2)) (fftCost (h+3)) := fft_product many
  have l : 2^h+1 ≤ 2^(h+2) := by
    rw [pow_add 2 h]
    have : 0 < 2^h := by positivity
    omega
  have j := (fromVec_fits v).more (show m ≤ 2^(h+2) by omega)
  have k := (fromVec_fits (fun i : Fin (m+r) => fun _ : Ω => d i.rev)).more bound
  have f := fromVec_free (v:=v) (A:=A) (fun i => emit_free (g i))
  let B := taps p ∪ taps q ∪ taps (fromVec v) ∪ taps (revPoly Ω d)
  have num : taps p ⊆ B := fun _ e => .inl (.inl (.inl e))
  have den : taps q ⊆ B := fun _ e => .inl (.inl (.inr e))
  have inp : taps (fromVec v) ⊆ B := fun _ e => .inl (.inr e)
  have b := (y.both f).both (rev_free d A)
  have c := ((w (z.den.more l) j den inp).both (.free num)).both
    (w j k inp (show taps (revPoly Ω d) ⊆ B from Set.subset_union_right))
  refine ⟨p,q,z,(b.next c).weaken ?_⟩
  rw [quickRaw]
  omega

theorem quick_verifier (many : 2^(h+3) ≤ Fintype.card F) (rows : Fintype.card I ≤ 2^h)
    (bound : m+r ≤ 2^(h+2)) (d : Fin (m+r) → F) (b : Fin r → F)
    (e : Module.Basis D F₂ F) (fp : Fixed P)
    (u : ∀ i j, lights e (a i) j ∈ P) (g : ∀ i j, lights e (v i) j ∈ P) :
    let cost := quickCheck h m r (Fintype.card D)
    Makes P (witness a v d b) cost cost := by
  let B := {f : Ω → F | ∀ j, lights e f j ∈ P}
  have w : bits e B ⊆ P := (bits_le e).mpr fun _ t => t
  obtain ⟨p,q,z,c⟩ := quick_arithmetic many rows bound d (a:=a) (v:=v) (A:=B) u g
  have y := c.check e fp w b (u:=wordAt (m:=m) (q*fromVec v)) (v:=wordAt p)
    (w:=rowAt m (fromVec v * revPoly Ω d))
    (fun _ => .inl (.inl (tap _ _))) (fun _ => .inl (.inr (tap _ _))) (fun _ => .inr (tap _ _))
  simp only [Fintype.card_fin] at y
  exact y.replace (witness_iff z v d b)

end

/-! ### Certificate -/

section
variable {F I D A : Type} [Field F] [Algebra F₂ F] [Fintype D]
    (e : Module.Basis D F₂ F) {m r t δ : ℕ}

abbrev Fill (I A D : Type) (m δ : ℕ) := Tablet I A (Fin m × D) δ

def proposal (j : Fin m) (x : Fill I A D m δ) :=
  e.equivFun.symm (fun d => x.2 (j,d))

theorem proposal_lights (j : Fin m) (d : D) :
    lights e (proposal e j) d ∈ (board I A (Fin m × D) δ).shows := by
  refine ⟨.inr (j,d),?_⟩
  intro x y t
  simp only [lights,high,digit,proposal,LinearEquiv.apply_symm_apply]
  exact congrArg (fun b => b = 1) (read_bit _ x y t)

theorem proposal_complete (u : I → Fin δ → A) (y : Fin m → F) :
    ∃ z, (fun j => proposal e j (u,z)) = y := by
  refine ⟨fun k => e.equivFun (y k.1) k.2,?_⟩
  funext j
  simp [proposal]

def chosenValue {T : Type} (a : I × (Fin δ → A) → F) (i : I) (x : Tablet I A T δ) := a (i,x.1 i)

variable [Fintype I]

omit [Algebra F₂ F] in
theorem sum_names (a : I × (Fin δ → A) → F) (d : Fin (2*t+r) → F) (u : I → Fin δ → A) :
    listSum (labels t r a d) u =
    hankel (2*t) r d (∑ i, moments (2*t) (a (i,u i))) := by
  rw [hankel_sum d univ (fun i => moments (2*t) (a (i,u i)))]
  rfl

theorem certificate_spec (a : I × (Fin δ → A) → F) (d : Fin (2*t+r) → F) (b : Fin r → F) :
    Certified Prod.fst (witness (chosenValue a) (proposal e) d b) =
      Feasible (labels t r a d) b := by
  funext z
  apply propext
  constructor
  · rintro ⟨⟨u,w⟩,⟨h,g⟩,j⟩
    refine ⟨u,j,?_⟩
    rw [sum_names]
    rw [h] at g
    exact g
  rintro ⟨u,j,g⟩
  rw [sum_names] at g
  obtain ⟨w,h⟩ := proposal_complete e u (∑ i, moments (2*t) (a (i,u i)))
  exact ⟨⟨u,w⟩,⟨h,by rw [h]; exact g⟩,j⟩

end

/-! ### Alphabet -/

section
variable {F I T : Type} [Field F] [Algebra F₂ F] {l δ : ℕ}

abbrev Chunk (l : ℕ) := Fin l → F₂
abbrev Symbol (δ l : ℕ) := Fin δ → Chunk l
abbrev Address (δ l : ℕ) := (Fin δ ⊕ Fin δ) × Fin l

def joinWord (v w : Symbol δ l) (d : Address δ l) := d.1.elim v w d.2

variable (e : Module.Basis (Address δ l) F₂ F) (g : I ↪ Symbol δ l)

def encode (v : I × Symbol δ l) :=
  e.equivFun.symm (joinWord (g v.1) v.2)

theorem encode_inj : Function.Injective (encode e g) := by
  intro u v s
  have w : joinWord (g u.1) u.2 = joinWord (g v.1) v.2 := e.equivFun.symm.injective s
  apply Prod.ext
  · apply g.injective
    exact funext fun i => funext fun j => congrFun w (.inl i,j)
  exact funext fun i => funext fun j => congrFun w (.inr i,j)

theorem encode_lights (i : I) (d : Address δ l) :
    lights e (chosenValue (encode e g) i) d ∈ (board I (Chunk l) T δ).shows := by
  have w (x : Tablet I (Chunk l) T δ) :
      lights e (chosenValue (encode e g) i) d x = (joinWord (g i) (x.1 i) d = 1) := by
    simp only [lights,high,digit,chosenValue,encode,LinearEquiv.apply_symm_apply]
  rw [funext w]
  rcases d with ⟨j|j,k⟩
  · exact ⟨.inl (i,j),fun _ _ _ => rfl⟩
  refine ⟨.inl (i,j),fun x y t => ?_⟩
  exact congrArg (fun c : Chunk l => c k = 1) (read_index i j x y t)

theorem address_card (δ l : ℕ) : Fintype.card (Address δ l) = 2*δ*l := by
  simp only [Address,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,two_mul]

theorem chunk_card (l : ℕ) : Fintype.card (Chunk l) = 2^l := by
  unfold Chunk F₂
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem symbol_count (δ l : ℕ) : Fintype.card (Symbol δ l) = 2^(δ*l) := by
  unfold Symbol
  rw [Fintype.card_fun,Fintype.card_fin,chunk_card,← pow_mul,mul_comm]

end

/-! ### Hyper Slots -/

section
variable {F I W : Type} [Field F] [Algebra F₂ F] [Fintype F]
    [Fintype I] [Fintype W] {k n s K l h r t δ j : ℕ}
variable [CharP F 2]

def slots (δ t r h l : ℕ) := t*δ + 2*t*(2*δ*l) + quickCheck h (2*t) r (2*δ*l)

def room (δ t r h l : ℕ) :=
  t*δ*2^l + 2*t*(2*δ*l)*2 + 4*quickCheck h (2*t) r (2*δ*l)

theorem scalar_exists (δ l : ℕ) (hl : 0 < δ*l) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra F₂ F) (_ : Fintype F) (_ : CharP F 2),
      Nonempty (Module.Basis (Address δ l) F₂ F) ∧
      Fintype.card F = Fintype.card (Symbol δ l)^2 := by
  let F := GaloisField 2 (2*δ*l)
  let _ : Fintype F := Fintype.ofFinite _
  have g : 2*δ*l ≠ 0 := by rw [mul_assoc]; omega
  let b := Module.finBasisOfFinrankEq F₂ F (GaloisField.finrank 2 g)
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨b.reindex (Fintype.equivFinOfCardEq (address_card δ l)).symm⟩,?_⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card 2 _ g,symbol_count,← pow_mul]
  congr 1
  ring

omit [Fintype F] [CharP F 2] in
theorem basis_vector {D : Type} [Fintype D] (e : Module.Basis D F₂ F) (u : 0 < Fintype.card D) :
    ∃ φ : F →+ F₂, ∃ z, φ z = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp u
  let φ : F →+ F₂ := ⟨⟨fun z => e.equivFun z i,by simp⟩,by simp⟩
  refine ⟨φ,e.equivFun.symm (fun _ => 1),?_⟩
  change e.equivFun _ i = 1
  simp

end

/-! ### Hyper Scale -/

section
variable {W : Type} [Fintype W] {δ j k n K l s : ℕ}

def required (δ j l : ℕ) := slots δ (2^14*2^j) (2^10*2^j) (j+14) l
def allowance (δ j l : ℕ) := room δ (2^14*2^j) (2^10*2^j) (j+14) l

end

/-! ### Hyper Counts -/

section
variable {W : Type} [Fintype W] {δ j k n K l s : ℕ}

theorem price_bound (j : ℕ) (a : j+60 ≤ δ*l) :
    required δ j l ≤ 2^32*2^j*(δ*l)^6 := by
  have h : 0 < l := Nat.pos_of_ne_zero (fun e => by simp [e] at a)
  have y : δ ≤ δ*l := Nat.le_mul_of_pos_right _ h
  have u : j+14+3 ≤ δ*l := by omega
  have v : j+14+3+1 ≤ δ*l := by omega
  let p := δ*l
  let x := 2^j
  unfold required slots quickCheck quickRaw treeCost fftCost gateCost
  rw [pow_add 2 (j+14) 3,pow_add 2 j 14,mul_assoc 2 δ l]
  calc
    _ ≤ 2^14*x*p + 2*(2^14*x)*(2*p) +
        ((x*2^14*128*p^3 + 2*(x*2^14*2^3*32*p^2)) * (2*p*(4+(2*p)^2*5)) +
          ((2*(2^14*x)+2^10*x)*(2*p*6+1)+1)) := by
          dsimp only [p,x]
          gcongr
    _ ≤ 2^32*x*p^6 := by
      have X : 0 < x := by unfold x; positivity
      have w (i : ℕ) (e : i ≤ 6) : x*p^i ≤ x*p^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < p from by unfold p; omega) e)
      linarith only [X,w 0 (by decide),w 1 (by decide),w 3 (by decide),w 4 (by decide),
        w 5 (by decide),Nat.zero_le (x*p^6)]

theorem room_bound (δ j l : ℕ) : allowance δ j l ≤ 2^14*2^j*δ*2^l + 4*required δ j l := by
  unfold allowance required room slots
  omega

theorem round_digits (j : ℕ) (a : 2 ≤ δ) :
    ∃ l, j+60 ≤ δ*l ∧ δ*l ≤ j+60+δ := by
  refine ⟨(j+60)/δ + 1,?_⟩
  have i := Nat.mod_add_div (j+60) δ
  have u := Nat.mod_lt (j+60) (show 0 < δ by omega)
  rw [mul_add,mul_one]
  omega

end

/-! ### Hyper Half -/

section
variable {W : Type} [Fintype W] {δ j k n K l s : ℕ}

theorem absorb_log (d : ℕ) : (d+33)^6 ≤ 33^6*2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have e : (d+1+33)^6 ≤ 2*(d+33)^6 := by
      linarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3),Nat.zero_le (d^4),
        Nat.zero_le (d^5),Nat.zero_le (d^6)]
    rw [pow_succ 2 d,← mul_assoc]
    exact e.trans (by rw [mul_comm 2]; exact Nat.mul_le_mul_right _ ih)

end

end MonotoneClique

#print axioms MonotoneClique.tree_step
#print axioms MonotoneClique.quick_tree
#print axioms MonotoneClique.quick_arithmetic
#print axioms MonotoneClique.quick_verifier
#print axioms MonotoneClique.proposal_lights
#print axioms MonotoneClique.proposal_complete
#print axioms MonotoneClique.sum_names
#print axioms MonotoneClique.certificate_spec
#print axioms MonotoneClique.encode_inj
#print axioms MonotoneClique.encode_lights
#print axioms MonotoneClique.address_card
#print axioms MonotoneClique.chunk_card
#print axioms MonotoneClique.symbol_count
#print axioms MonotoneClique.scalar_exists
#print axioms MonotoneClique.basis_vector
#print axioms MonotoneClique.price_bound
#print axioms MonotoneClique.room_bound
#print axioms MonotoneClique.round_digits
#print axioms MonotoneClique.absorb_log
