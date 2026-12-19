import Transversals
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Moments -/

section
variable {F V : Type} [Field F] {m n t r : ℕ} {a : V → F}

def moments (m : ℕ) (x : F) (j : Fin m) := x^j.val

theorem recover_coefficients (S : Finset V) (ha : Function.Injective a) (w : V → F)
    (h : ∀ i < S.card, (∑ x ∈ S, w x * a x ^ i) = 0) :
    ∀ x ∈ S, w x = 0 := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card by simp)).symm
  have u : Function.Injective (fun j => a (e j).val) :=
    ha.comp (Subtype.val_injective.comp e.injective)
  have z : (fun j => w (e j).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero u
    intro i
    simpa only [← e.sum_comp (fun y => w y.val * a y.val ^ i.val)] using
      (show (∑ y : S, w y.val * a y.val ^ i.val) = 0 by
        rw [← sum_subtype S (p:=fun x => x ∈ S) (fun _ => Iff.rfl)
          (fun x => w x * a x ^ i.val)]
        exact h _ i.isLt)
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  simpa [hj] using congrFun z j

theorem moments_separate (ha : Function.Injective a) {S T : Finset V}
    (l : S.card + T.card ≤ m)
    (h : codeSum (fun v => moments m (a v)) S = codeSum (fun v => moments m (a v)) T) :
    S = T := by
  let w (U : Finset V) (x : V) : F := if x ∈ U then 1 else 0
  have z (U : Finset V) (u : U ⊆ S ∪ T) (i : ℕ) :
      (∑ x ∈ S ∪ T, w U x * a x ^ i) = ∑ x ∈ U, a x ^ i := by
    simp only [w,ite_mul,zero_mul,one_mul,← sum_filter]
    rw [show ((S ∪ T).filter fun x => x ∈ U) = U by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun e => u e)]
  have d := recover_coefficients (S ∪ T) ha (fun x => w S x - w T x) (by
    intro i hi
    simp only [sub_mul,sum_sub_distrib,z S subset_union_left,z T subset_union_right]
    apply sub_eq_zero.mpr
    have u : i < m := hi.trans_le ((card_union_le _ _).trans l)
    simpa only [codeSum,Finset.sum_apply,moments] using congrFun h ⟨i,u⟩)
  ext x
  by_cases hx : x ∈ S ∪ T
  · have e := sub_eq_zero.mp (d x hx)
    by_cases s : x ∈ S <;> by_cases t : x ∈ T <;> simp_all [w]
  simp_all

end

/-! ### Hankel -/

section
variable {F V : Type} [Field F] {m n t r : ℕ} {a : V → F}

/-- One independent field element on each anti-diagonal (the final one is unused). -/
def hankel (m r : ℕ) (d : Fin (m+r) → F) (v : Fin m → F) (i : Fin r) :=
  ∑ j : Fin m, d ⟨i.val+j.val,by omega⟩ * v j

theorem hankel_add (d e : Fin (m+r) → F) (v : Fin m → F) :
    hankel m r (d+e) v = hankel m r d v + hankel m r e v := by
  ext i
  simp [hankel,add_mul,sum_add_distrib]

theorem hankel_sub (d : Fin (m+r) → F) (v w : Fin m → F) :
    hankel m r d (v-w) = hankel m r d v - hankel m r d w := by
  ext i
  simp [hankel,mul_sub,sum_sub_distrib]

theorem hankel_sum (d : Fin (m+r) → F) (S : Finset V) (v : V → Fin m → F) :
    hankel m r d (∑ i ∈ S, v i) = ∑ i ∈ S, hankel m r d (v i) := by
  ext i
  simp only [hankel,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem hankel_prefix (v : Fin m → F) (h : v ≠ 0) (b : Fin r → F)
    (n : ℕ) (l : n ≤ r) : ∃ d, ∀ i : Fin r, i.val < n → hankel m r d v i = b i := by
  let S := univ.filter fun j => v j ≠ 0
  have hn : S.Nonempty := by
    by_contra t
    apply h
    ext j
    exact of_not_not fun e => t ⟨j,mem_filter.mpr ⟨mem_univ j,e⟩⟩
  let a := S.max' hn
  have p : v a ≠ 0 := (mem_filter.mp (S.max'_mem hn)).2
  induction n with
  | zero => exact ⟨0,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨d,u⟩ := ih (by omega)
    let i : Fin r := ⟨n,by omega⟩
    let c := (b i - hankel m r d v i) / v a
    let e (j : Fin (m+r)) := if j.val = n + a.val then c else 0
    refine ⟨d+e,fun k hk => ?_⟩
    rw [hankel_add,Pi.add_apply]
    by_cases z : k.val < n
    · rw [u _ z]
      have w : hankel m r e v k = 0 := by
        refine sum_eq_zero fun j _ => ?_
        by_cases t : v j = 0
        · rw [t,mul_zero]
        have : j ≤ a := S.le_max' j (mem_filter.mpr ⟨mem_univ _,t⟩)
        simp [e,show k.val+j.val ≠ n+a.val by omega]
      rw [w,add_zero]
    have g : k = i := Fin.ext (by change k.val = n; omega)
    have w : hankel m r e v i = b i - hankel m r d v i := by
      rw [hankel,sum_eq_single_of_mem a (mem_univ _) (by
        intro j _ t
        simp [e,i,show j.val ≠ a.val from fun r => t (Fin.ext r)])]
      simp [e,i,c,div_mul_cancel₀ _ p]
    rw [g,w,add_sub_cancel]

theorem hankel_onto (v : Fin m → F) (h : v ≠ 0) :
    Function.Surjective (fun d => hankel m r d v) := by
  intro b
  obtain ⟨d,u⟩ := hankel_prefix v h b r le_rfl
  exact ⟨d,funext fun i => u i i.isLt⟩

end

/-! ### Codebook -/

section
variable {F V : Type} [Field F] {m n t r : ℕ} {a : V → F}

theorem uniform_kernel {D B : Type} [AddCommGroup D] [Fintype D]
    [AddCommGroup B] [Fintype B] (f : D → B)
    (u : Function.Surjective f) (add : ∀ x y, f (x+y) = f x + f y) :
    prob (fun d => f d = 0) = (Fintype.card B:ℝ)⁻¹ := by
  have h (b : B) : avg (fun d => flag (f d = 0)) = avg (fun d => flag (f d = b)) := by
    obtain ⟨x,hx⟩ := u b
    apply avg_iso (Equiv.addRight x)
    intro d
    change flag (f d = 0) = flag (f (d+x) = b)
    rw [add,hx,add_eq_right]
  have t := avg_swap (fun b d => flag (f d = b))
  have l (d : D) : avg (fun b => flag (f d = b)) = (Fintype.card B:ℝ)⁻¹ := by
    simpa only [eq_comm] using avg_point (f d)
  simp_rw [← h,l,avg_const] at t
  exact t

variable [Fintype F]

def labels (t r : ℕ) (a : V → F) (d : Fin (2*t+r) → F) (v : V) :=
  hankel (2*t) r d (moments (2*t) (a v))

theorem labels_free (t r : ℕ) (ha : Function.Injective a) :
    AlmostFree (labels t r a) t := by
  intro S T s u ne
  let f v := moments (2*t) (a v)
  let z := codeSum f S - codeSum f T
  have hz : z ≠ 0 := sub_ne_zero.mpr
    (fun e => ne (moments_separate ha (by omega) e))
  have e := uniform_kernel (fun d => hankel (2*t) r d z)
    (hankel_onto z hz) (fun d e => hankel_add d e z)
  simp only [z,hankel_sub,codeSum,hankel_sum,sub_eq_zero] at e
  exact e.le

end

/-! ### Binary Field -/

section
variable {F V : Type} [Field F] {m n t r : ℕ} {a : V → F}

abbrev F₂ := ZMod 2

def binarySign (a : F₂) : ℝ := if a = 0 then 1 else -1

theorem binarySign_add (a b : F₂) :
    binarySign (a+b) = binarySign a * binarySign b := by
  have h : ∀ c : F₂, c = 0 ∨ c = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
    norm_num [binarySign]
  decide

def pairSign (φ : F →+ F₂) (b x : Fin r → F) : ℝ :=
  binarySign (φ (∑ i, b i * x i))

theorem pair_second (φ : F →+ F₂) (b x y : Fin r → F) :
    pairSign φ b (x+y) = pairSign φ b x * pairSign φ b y := by
  simp only [pairSign,Pi.add_apply,mul_add,sum_add_distrib,map_add,binarySign_add]

theorem pair_twist (φ : F →+ F₂) (hw : ∃ w, φ w = 1) {b : Fin r → F} (h : b ≠ 0) :
    ∃ y, pairSign φ b y = -1 := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change b i ≠ 0 at hi
  refine ⟨fun j => if i=j then w / b i else 0,?_⟩
  have u : (∑ j, b j * (if i=j then w / b i else 0)) = w := by
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ ne
      simp [Ne.symm ne])]
    simp [div_eq_mul_inv,mul_comm (b i),hi]
  rw [pairSign,u,hw]
  simp [binarySign]

def fieldParity [Fintype F] (r : ℕ) (φ : F →+ F₂) (hw : ∃ w, φ w = 1) :
    Parity (Fin r → F) (Fin r → F) where
  val := pairSign φ
  sign := by
    intro b x
    unfold pairSign binarySign
    split <;> simp
  add := by
    intro a b x
    simp only [pairSign,Pi.add_apply,add_mul,sum_add_distrib,map_add,binarySign_add]
  fair := by
    intro b h
    obtain ⟨y,hy⟩ := pair_twist φ hw h
    have w : avg (fun x => pairSign φ b x * (-1)) = avg (pairSign φ b) := by
      apply avg_iso (Equiv.addRight y)
      intro x
      change _ = pairSign φ b (x+y)
      rw [pair_second,hy]
    rw [avg_right] at w
    linarith

end

/-! ### Sizes -/

section
variable {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {k t r q : ℕ}

theorem scale_arith (p : 2 ≤ k) (u : t = 2^14*k) (w : r = 2^10*k) (v : 2^60*k ≤ q) :
    8*(t*q+1)^(256*k) ≤ (q^2)^r ∧
    16*(t*q+1)^(2*k)*(q^2)^r*q^(2*k) ≤ q^t := by
  have z : t+1 ≤ q := by norm_num at u v; omega
  have a : 16 ≤ q := by norm_num at v; omega
  have l : t*q+1 ≤ q^2 := by
    have e := Nat.mul_le_mul_right q z
    rw [add_mul,one_mul] at e
    rw [sq]; omega
  constructor
  · calc
      _ ≤ q^1*(q^2)^(256*k) := Nat.mul_le_mul (by rw [pow_one]; omega) (Nat.pow_le_pow_left l _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by norm_num at w; omega)
  calc
    _ ≤ q^1*(q^2)^(2*k)*(q^2)^r*q^(2*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by rw [pow_one]; omega) (Nat.pow_le_pow_left l _)))
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by norm_num at u w; omega)

theorem scale_lists (p : 2 ≤ k) (u : Fintype.card I = 2^14*k) (w : r = 2^10*k)
    (v : 2^60*k ≤ Fintype.card J) (f : Fintype.card F = Fintype.card J ^ 2) :
    Scale I J (Fin r → F) k := by
  have e := scale_arith p u w v
  refine ⟨p,by norm_num at u; omega,v,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,f]
    exact e.1
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,f]
  exact e.2

end

/-! ### Hard Pairs -/

section
variable {I J D B X : Type} [Fintype I] [Fintype J] [Fintype D] [Nonempty D]
    [AddCommGroup B] [Fintype B] {A : D → I × J → B} {k l : ℕ}


/-- In an elementary abelian 2-group this is membership of the target
in the binary span of the indicated columns. -/
def Generated {V : Type} (A : V → B) (b : B) : Bit (Bit V) :=
  fun z => ∃ S, holds z S ∧ codeSum A S = b

omit [Fintype J] [Fintype B] in
theorem feasible_implies {g : I × J → B} {b : B} {z : Bit (I × J)}
    (h : Feasible g b z) : Generated g b z := by
  obtain ⟨j,a,t⟩ := h
  refine ⟨choiceSet j,?_,by rw [list_choice,t]⟩
  intro i l
  obtain ⟨v,_,rfl⟩ := mem_map.mp l
  exact a v

end

end MonotoneClique

#print axioms MonotoneClique.recover_coefficients
#print axioms MonotoneClique.moments_separate
#print axioms MonotoneClique.hankel_add
#print axioms MonotoneClique.hankel_sub
#print axioms MonotoneClique.hankel_sum
#print axioms MonotoneClique.hankel_prefix
#print axioms MonotoneClique.hankel_onto
#print axioms MonotoneClique.uniform_kernel
#print axioms MonotoneClique.labels_free
#print axioms MonotoneClique.binarySign_add
#print axioms MonotoneClique.pair_second
#print axioms MonotoneClique.pair_twist
#print axioms MonotoneClique.scale_arith
#print axioms MonotoneClique.scale_lists
#print axioms MonotoneClique.feasible_implies
