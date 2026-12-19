import ArithmeticCost
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Lengths -/

section
open Polynomial
variable {R : Type} [CommRing R] {p q : Polynomial R} {m n k : ℕ}

def Fits (n : ℕ) (p : Polynomial R) := ∀ i, n ≤ i → p.coeff i = 0

theorem Fits.more (h : Fits n p) (e : n ≤ m) : Fits m p :=
  fun i l => h i (e.trans l)

theorem Fits.add (h : Fits n p) (e : Fits n q) : Fits n (p+q) := by
  intro i l
  rw [coeff_add,h i l,e i l,add_zero]

theorem Fits.mul (h : Fits m p) (e : Fits n q) : Fits (m+n-1) (p*q) := by
  intro i l
  rw [coeff_mul]
  refine sum_eq_zero fun b hb => ?_
  have g := mem_antidiagonal.mp hb
  by_cases a : m ≤ b.1
  · rw [h _ a,zero_mul]
  rw [e _ (by omega),mul_zero]

theorem fits_sum {I : Type} (S : Finset I) {f : I → Polynomial R} (h : ∀ i ∈ S, Fits m (f i)) :
    Fits m (∑ i ∈ S, f i) := by
  intro j l
  rw [finsetSum_coeff]
  exact sum_eq_zero fun i e => h i e j l

theorem Fits.scale (h : Fits n p) (c : R) : Fits n (C c * p) := by
  intro i l
  rw [coeff_C_mul,h i l,mul_zero]

def series (n : ℕ) (f : ℕ → R) := ∑ i ∈ range n, C (f i) * X^i

theorem series_coeff (n : ℕ) (f : ℕ → R) (i : ℕ) :
    (series n f).coeff i = if i < n then f i else 0 := by
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]

theorem series_low (f : ℕ → R) (l : k < n) : (series n f).coeff k = f k := by
  rw [series_coeff,if_pos l]

theorem series_fits (n : ℕ) (f : ℕ → R) : Fits n (series n f) := by
  intro i l
  rw [series_coeff,if_neg (by omega)]

theorem Fits.expand (h : Fits n p) : series n p.coeff = p := by
  ext i
  rw [series_coeff]
  split
  · rfl
  exact (h _ (by omega)).symm

theorem Fits.unit (h : Fits 1 p) : p = C (p.coeff 0) := by
  have g := h.expand
  simpa [series] using g.symm

end

/-! ### Coefficients -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}

def taps (p : Polynomial (Ω → F)) : Wires Ω F := Set.range p.coeff

theorem tap (p : Polynomial (Ω → F)) (i : ℕ) : p.coeff i ∈ taps p := ⟨i,rfl⟩

theorem tap_le (h : taps p ⊆ A) (i : ℕ) : Emit A (p.coeff i) 0 :=
  emit_free (h (tap _ _))

theorem taps_cost (a : Fits n p) (g : ∀ i < n, Emit A (p.coeff i) s) :
    Steps A (taps p) (n*s) := by
  have e := emit_all (w:=fun i : Fin n => p.coeff i.val) (fun i => g _ i.isLt)
  rw [Fintype.card_fin] at e
  refine (e.both (Steps.const A 0)).use ?_
  rintro _ ⟨i,rfl⟩
  by_cases h : i < n
  · exact .inl ⟨⟨i,h⟩,rfl⟩
  right
  exact a i (by omega)

theorem series_cost {f : ℕ → Ω → F} (g : ∀ i < n, Emit A (f i) s) :
    Steps A (taps (series n f)) (n*s) := by
  apply taps_cost (series_fits n f)
  intro i h
  rw [series_low _ h]
  exact g i h

theorem constant_cost (a : Emit A (p.coeff 0) s) (e : Fits 1 p) :
    Steps A (taps p) s := by
  rw [← one_mul s]
  apply taps_cost e
  intro i h
  rwa [show i = 0 by omega]

theorem taps_add (hp : Fits n p) (hq : Fits n q) (a : taps p ⊆ A) (b : taps q ⊆ A) :
    Steps A (taps (p+q)) n := by
  rw [← mul_one n]
  apply taps_cost (hp.add hq)
  intro i _
  rw [coeff_add]
  exact .add (a (tap _ _)) (b (tap _ _))

theorem emit_vector_sum [Fintype I] {f : I → Ω → F} (g : ∀ i, Emit A (f i) s) :
    Emit A (∑ i, f i) (Fintype.card I*(s+1)) :=
  (emit_univ g).congr fun x => (Finset.sum_apply x _ _).symm

theorem emit_shift {k : ℕ} {p : Polynomial (Ω → F)} (h : taps p ⊆ A) (i : ℕ) :
    Emit A ((p * Polynomial.X^k).coeff i) 0 := by
  rw [coeff_mul_X_pow']
  split
  · exact tap_le h _
  exact Steps.const A 0

theorem emit_scale {f : Ω → F} (h : Emit A f s) (c : F) :
    Emit A ((fun _ => c) * f) (s+1) := h.smul c

end

/-! ### Blocks -/

section
open Polynomial
variable {R : Type} [CommRing R] {p q : Polynomial R} {m n k : ℕ}

def block (p : Polynomial R) (n j : ℕ) := series n fun i => p.coeff (j*n+i)

theorem expand_blocks (p : Polynomial R) (n k : ℕ) :
    (∑ j ∈ range k, block p n j * (X^n)^j) = series (k*n) p.coeff := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,series,series,sum_range_add]
    congr 1
    rw [block,series,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← pow_mul,← pow_add,Nat.mul_comm n k,Nat.add_comm i]

theorem Fits.pieces (a : Fits (k*n) p) :
    (∑ j : Fin k, block p n j.val * (X^n)^j.val) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => block p n j * (X^n)^j),expand_blocks,a.expand]

variable {F Ω : Type} [Field F] {b : ℕ}

def scalars (F Ω : Type) [Field F] : F →+* Polynomial (Ω → F) :=
  Polynomial.C.comp (Pi.constRingHom Ω F)

end

/-! ### Unmix -/

section
open Polynomial

def Times (F Ω : Type) [Field F] (n s : ℕ) :=
  ∀ {p q : Polynomial (Ω → F)} {A : Wires Ω F}, Fits n p → Fits n q →
    taps p ⊆ A → taps q ⊆ A → Steps A (taps (p*q)) s

end

/-! ### Fast -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}

theorem one_cost : Times F Ω 1 1 := by
  intro p q A a b h e
  have t : Fits 1 (p*q) := a.mul b
  apply constant_cost _ t
  have w : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
    rw [a.unit,b.unit,← map_mul]
    simp
  rw [w]
  exact .mul (h (tap _ _)) (e (tap _ _))

theorem Times.loosen (a : Times F Ω n s) (l : m ≤ n) (c : s ≤ t) : Times F Ω m t :=
  fun u v p q => (a (u.more l) (v.more l) p q).weaken c

end

/-! ### Precision -/

section
open Polynomial
variable {R : Type} [CommRing R] {p q : Polynomial R} {m n k : ℕ}

variable {a b : Polynomial R}

def Low (m : ℕ) (p q : Polynomial R) := ∀ i, i < m → p.coeff i = q.coeff i

theorem Low.add (g : Low m p q) (h : Low m a b) : Low m (p+a) (q+b) := by
  intro i hi
  rw [coeff_add,coeff_add,g i hi,h i hi]

theorem Low.mul (g : Low m p q) (a : Polynomial R) : Low m (a*p) (a*q) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun e he => ?_
  have := mem_antidiagonal.mp he
  rw [g _ (by omega)]

theorem Low.zero_cancel (h : a.coeff 0 = 1) (z : Low m (a*p) 0) : Low m p 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have u := z i hi
    rw [coeff_mul,sum_eq_single_of_mem (0,i) (mem_antidiagonal.mpr (by simp)) (by
      rintro ⟨j,k⟩ e t
      have v : j+k = i := mem_antidiagonal.mp e
      have n : k < i := by
        by_contra! g
        exact t (Prod.ext (by dsimp; omega) (by dsimp; omega))
      dsimp only
      rw [ih k n (by omega),coeff_zero,mul_zero])] at u
    simpa only [h,one_mul] using u

theorem Low.cancel (h : a.coeff 0 = 1) (z : Low m (a*p) (a*q)) : Low m p q := by
  have g : Low m (a*(p-q)) 0 := by
    intro i hi
    rw [mul_sub,coeff_sub,z i hi,sub_self,coeff_zero]
  intro i hi
  exact sub_eq_zero.mp (by simpa only [coeff_sub,coeff_zero] using Low.zero_cancel h g i hi)

theorem Low.instantiate {Ω F : Type} [Field F] {p q t : Polynomial (Ω → F)}
    (a : Low m (q*t) p) (z : q.coeff 0 = 1) (u : Polynomial (Ω → F)) (x : Ω) :
    (∀ i, i < m → (q*u).coeff i x = p.coeff i x) ↔
    (∀ i, i < m → u.coeff i x = t.coeff i x) := by
  let e := Pi.evalRingHom (fun _ : Ω => F) x
  have h : (∀ i, i < m → (q*u).coeff i x = p.coeff i x) ↔
      Low m (q.map e * u.map e) (q.map e * t.map e) := by
    rw [← Polynomial.map_mul,← Polynomial.map_mul]
    simp only [Low,coeff_map]
    constructor
    · intro g i l
      rw [a i l]; exact g i l
    intro g i l
    rw [← a i l]; exact g i l
  rw [h]
  have b : (q.map e).coeff 0 = 1 := by rw [coeff_map,z,map_one]
  have v : Low m (u.map e) (t.map e) ↔ (∀ i, i < m → u.coeff i x = t.coeff i x) := by
    simp only [Low,coeff_map]; rfl
  rw [← v]
  exact ⟨Low.cancel b,fun k => k.mul _⟩

end

/-! ### Geometric -/

section
open Polynomial
variable {R : Type} [CommRing R] {p q : Polynomial R} {m n k : ℕ}

structure Fraction (m n : ℕ) (t p q : Polynomial R) : Prop where
  num : Fits (n+1) p
  den : Fits (n+1) q
  unit : q.coeff 0 = 1
  precise : Low m (q*t) p

theorem Fraction.join {t w a b : Polynomial R}
    (h : Fraction m n t p q) (e : Fraction m n w a b) :
    Fraction m (2*n) (t+w) (b*p+q*a) (b*q) := by
  refine ⟨((e.den.mul h.num).more (by omega)).add ((h.den.mul e.num).more (by omega)),
    (e.den.mul h.den).more (by omega),?_,?_⟩
  · rw [mul_coeff_zero,h.unit,e.unit,mul_one]
  rw [show b*q*(t+w) = b*(q*t)+q*(b*w) by ring]
  exact (h.precise.mul _).add (e.precise.mul _)

def geometric (m : ℕ) (x : R) := series m (fun i => x^i)
def factorZ (x : R) : Polynomial R := 1 - C x * X

theorem one_fits (n : ℕ) : Fits (n+1) (1 : Polynomial R) := by
  intro i h
  rw [coeff_one,if_neg (by omega)]

theorem factor_coeff (x : R) (i : ℕ) :
    (factorZ x).coeff i = (if i = 0 then 1 else 0) - x*(if 1 = i then 1 else 0) := by
  rw [factorZ,coeff_sub,coeff_one,coeff_C_mul,coeff_X]

theorem geometric_fraction (m : ℕ) (x : R) :
    Fraction m 1 (geometric m x) 1 (factorZ x) := by
  refine ⟨one_fits 1,?_,by simp [factor_coeff],?_⟩
  · intro i h
    simp [factor_coeff,show i ≠ 0 by omega,show 1 ≠ i by omega]
  intro i h
  rw [factorZ,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,geometric,series_low _ h,pow_zero,coeff_one_zero,mul_zero,sub_zero]
  | succ i =>
    rw [coeff_X_mul,geometric,series_low _ h,series_low _ (show i < m by omega),
      pow_succ',sub_self,coeff_one,if_neg (by omega)]

theorem zero_fraction (m : ℕ) : Fraction m 1 (0 : Polynomial R) 0 1 :=
  ⟨by simp [Fits],one_fits 1,coeff_one_zero,by simp [Low]⟩

end

/-! ### Fraction Cost -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {u v : Polynomial (Ω → F)} {k : ℕ}

def FractionCost (m n : ℕ) (u : Polynomial (Ω → F)) (A : Wires Ω F) (s : ℕ) :=
  ∃ p q, Fraction m n u p q ∧ Steps A (taps p ∪ taps q) s

theorem FractionCost.join (a : FractionCost m n u A s) (b : FractionCost m n v A s)
    (h : Times F Ω (n+1) t) :
    FractionCost m (2*n) (u+v) A (s+s+(t+t+(2*n+1)+t)) := by
  obtain ⟨p,q,l,c⟩ := a
  obtain ⟨r,w,d,e⟩ := b
  let B := taps p ∪ taps q ∪ (taps r ∪ taps w)
  have wp : Steps B (taps (w*p)) t :=
    h d.den l.num (fun _ z => .inr (.inr z)) (fun _ z => .inl (.inl z))
  have qr : Steps B (taps (q*r)) t :=
    h l.den d.num (fun _ z => .inl (.inr z)) (fun _ z => .inr (.inl z))
  have wq : Steps B (taps (w*q)) t :=
    h d.den l.den (fun _ z => .inr (.inr z)) (fun _ z => .inl (.inr z))
  have y : Steps B (taps (w*p+q*r)) (t+t+(2*n+1)) := by
    exact (wp.both qr).next (taps_add ((d.den.mul l.num).more (by omega))
      ((l.den.mul d.num).more (by omega)) Set.subset_union_left Set.subset_union_right)
  exact ⟨_,_,l.join d,(c.both e).next (y.both wq)⟩

theorem cost_unit (A : Wires Ω F) : Steps A (taps 1) 0 := by
  apply constant_cost _ (one_fits 0)
  rw [coeff_one_zero]
  exact Steps.const A 1

theorem cost_empty (m : ℕ) (A : Wires Ω F) : FractionCost m 1 0 A 2 := by
  have e : Steps A (taps 0) 0 :=
    constant_cost (by rw [coeff_zero]; exact Steps.const A 0) (by simp [Fits])
  exact ⟨_,_,zero_fraction m,(e.both (cost_unit A)).weaken (by decide)⟩

theorem cost_factor (m : ℕ) {x : Ω → F} (e : x ∈ A) :
    FractionCost m 1 (geometric m x) A 2 := by
  have a : Steps A (taps (factorZ x)) (2*1) := by
    apply taps_cost (geometric_fraction m x).den
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [(geometric_fraction m x).unit]
      exact (Steps.const A 1).weaken (by decide)
    simp [factor_coeff]
    exact (emit_free e).minus
  exact ⟨_,_,geometric_fraction m x,(cost_unit A).both a⟩

end

/-! ### Moment Tree -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}

def Tree (F Ω I : Type) [Field F] (n s : ℕ) :=
  ∀ (m : ℕ) (x : I → Ω → F) (A : Wires Ω F) (S : Finset I),
    S.card ≤ n → (∀ i, x i ∈ A) → FractionCost m n (∑ i ∈ S, geometric m (x i)) A s

theorem Tree.more (a : Tree F Ω I n s) (h : s ≤ t) : Tree F Ω I n t := by
  intro m x A S l w
  obtain ⟨p,q,c,d⟩ := a m x A S l w
  exact ⟨p,q,c,d.weaken h⟩

theorem tree_one : Tree F Ω I 1 2 := by
  intro m x A S l w
  rcases show S.card = 0 ∨ S.card = 1 by omega with e|e
  · rw [card_eq_zero.mp e,sum_empty]
    exact cost_empty m A
  obtain ⟨i,rfl⟩ := card_eq_one.mp e
  rw [sum_singleton]
  exact cost_factor m (w i)

theorem Tree.pair (a : Tree F Ω I n s) (h : Times F Ω (n+1) t) :
    Tree F Ω I (2*n) (s+s+(t+t+(2*n+1)+t)) := by
  intro m x A S l w
  obtain ⟨T,_,b,e⟩ := exists_subsuperset_card_eq (empty_subset S)
    (show (∅ : Finset I).card ≤ min n S.card by simp) (min_le_right n S.card)
  have c : (S \ T).card ≤ n := by rw [card_sdiff_of_subset b,e]; omega
  have d := (a m x A (S \ T) c w).join (a m x A T (by omega) w) h
  rw [sum_sdiff b] at d
  exact d

end

/-! ### Convolution -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {r : ℕ}

def fromVec {R : Type} [CommRing R] (v : Fin m → R) :=
  series m (fun j => if h : j < m then v ⟨j,h⟩ else 0)

theorem fromVec_fits {R : Type} [CommRing R] (v : Fin m → R) : Fits m (fromVec v) :=
  series_fits _ _

theorem fromVec_given {R : Type} [CommRing R] (v : Fin m → R) (j : Fin m) :
    (fromVec v).coeff j.val = v j := by
  rw [fromVec,series_low _ j.isLt,dif_pos j.isLt]

theorem fromVec_sum {R : Type} [CommRing R] (v : Fin m → R) :
    fromVec v = ∑ j, C (v j) * X^j.val := by
  let f (i : ℕ) := if h : i < m then v ⟨i,h⟩ else 0
  change (∑ i ∈ range m, C (f i)*X^i) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [f]

theorem fromVec_free {v : Fin m → Ω → F} (g : ∀ i, Emit A (v i) 0) :
    Steps A (taps (fromVec v)) 0 := by
  have h : Steps A (taps (fromVec v)) (m*0) := by
    apply taps_cost (fromVec_fits _)
    intro j hj
    exact fromVec_given v ⟨j,hj⟩ ▸ g ⟨j,hj⟩
  simpa using h

def revPoly (Ω : Type) (d : Fin n → F) :=
  fromVec (fun j : Fin n => fun _ : Ω => d j.rev)

theorem rev_free (d : Fin n → F) (A : Wires Ω F) : Steps A (taps (revPoly Ω d)) 0 :=
  fromVec_free fun _ => Steps.const A _

def rowIndex (m : ℕ) (i : Fin r) := m+r-1-i.val

theorem rev_coeff (d : Fin (m+r) → F) (i : Fin r) (j : Fin m) :
    (revPoly Ω d * X^j.val).coeff (rowIndex m i) =
      fun _ : Ω => d ⟨i.val+j.val,by omega⟩ := by
  rw [coeff_mul_X_pow',if_pos (by unfold rowIndex; omega)]
  let a : Fin (m+r) := ⟨rowIndex m i - j.val,by unfold rowIndex; omega⟩
  have e : a.rev = ⟨i.val+j.val,by omega⟩ := by
    ext
    simp [a,Fin.rev,rowIndex]
    omega
  unfold revPoly
  have u := fromVec_given (fun k : Fin (m+r) => fun _ : Ω => d k.rev) a
  rw [e] at u
  exact u

theorem compress_coeff (v : Fin m → Ω → F) (d : Fin (m+r) → F)
    (x : Ω) (i : Fin r) :
    (fromVec v * revPoly Ω d).coeff (rowIndex m i) x =
      hankel m r d (fun j => v j x) i := by
  rw [fromVec_sum,sum_mul,finsetSum_coeff,Finset.sum_apply,hankel]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,mul_comm _ (revPoly Ω d),coeff_C_mul,rev_coeff,Pi.mul_apply,mul_comm]

end

/-! ### Checks -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {r : ℕ}
variable [Fintype I] {a : I → Ω → F} {v : Fin m → Ω → F}

def witness (a : I → Ω → F) (v : Fin m → Ω → F) (d : Fin (m+r) → F) (b : Fin r → F) :
    Bit Ω := fun x =>
  (fun j => v j x) = ∑ i, moments m (a i x) ∧ hankel m r d (fun j => v j x) = b

def wordAt (p : Polynomial (Ω → F)) (i : Fin m) := p.coeff i.val

def rowAt (m : ℕ) (p : Polynomial (Ω → F)) (i : Fin r) := p.coeff (rowIndex m i)

theorem moments_check (z : Fraction m n (∑ i, geometric m (a i)) p q)
    (v : Fin m → Ω → F) (x : Ω) :
    Matches (wordAt (m:=m) (q*fromVec v)) (wordAt p) x ↔
    (fun j => v j x) = ∑ i, moments m (a i x) := by
  have w (j : Fin m) :
      (∑ i, geometric m (a i)).coeff j.val x = (∑ i, moments m (a i x)) j := by
    simp only [finsetSum_coeff,geometric,series_low _ j.isLt,Finset.sum_apply,Pi.pow_apply,moments]
  have u := z.precise.instantiate z.unit (fromVec v) x
  constructor
  · intro h
    have e := u.mp (fun k l => h ⟨k,l⟩)
    funext j
    rw [← w,← e _ j.isLt,fromVec_given]
  intro h j
  apply u.mpr _ _ j.isLt
  intro k l
  let j : Fin m := ⟨k,l⟩
  exact congrFun (fromVec_given v j) x |>.trans ((congrFun h j).trans (w j).symm)

theorem witness_iff (z : Fraction m n (∑ i, geometric m (a i)) p q)
    (v : Fin m → Ω → F) (d : Fin (m+r) → F) (b : Fin r → F) (x : Ω) :
    (Matches (wordAt (m:=m) (q*fromVec v)) (wordAt p) x ∧
      ∀ i, rowAt m (fromVec v * revPoly Ω d) i x = b i) ↔ witness a v d b x := by
  rw [moments_check z v x,witness]
  simp only [rowAt,compress_coeff,funext_iff]

end

end MonotoneClique

#print axioms MonotoneClique.Fits.more
#print axioms MonotoneClique.Fits.add
#print axioms MonotoneClique.Fits.mul
#print axioms MonotoneClique.fits_sum
#print axioms MonotoneClique.Fits.scale
#print axioms MonotoneClique.series_coeff
#print axioms MonotoneClique.series_low
#print axioms MonotoneClique.series_fits
#print axioms MonotoneClique.Fits.expand
#print axioms MonotoneClique.Fits.unit
#print axioms MonotoneClique.tap
#print axioms MonotoneClique.tap_le
#print axioms MonotoneClique.taps_cost
#print axioms MonotoneClique.series_cost
#print axioms MonotoneClique.constant_cost
#print axioms MonotoneClique.taps_add
#print axioms MonotoneClique.emit_vector_sum
#print axioms MonotoneClique.emit_shift
#print axioms MonotoneClique.emit_scale
#print axioms MonotoneClique.expand_blocks
#print axioms MonotoneClique.Fits.pieces
#print axioms MonotoneClique.one_cost
#print axioms MonotoneClique.Times.loosen
#print axioms MonotoneClique.Low.add
#print axioms MonotoneClique.Low.mul
#print axioms MonotoneClique.Low.zero_cancel
#print axioms MonotoneClique.Low.cancel
#print axioms MonotoneClique.Low.instantiate
#print axioms MonotoneClique.Fraction.join
#print axioms MonotoneClique.one_fits
#print axioms MonotoneClique.factor_coeff
#print axioms MonotoneClique.geometric_fraction
#print axioms MonotoneClique.zero_fraction
#print axioms MonotoneClique.FractionCost.join
#print axioms MonotoneClique.cost_unit
#print axioms MonotoneClique.cost_empty
#print axioms MonotoneClique.cost_factor
#print axioms MonotoneClique.Tree.more
#print axioms MonotoneClique.tree_one
#print axioms MonotoneClique.Tree.pair
#print axioms MonotoneClique.fromVec_fits
#print axioms MonotoneClique.fromVec_given
#print axioms MonotoneClique.fromVec_sum
#print axioms MonotoneClique.fromVec_free
#print axioms MonotoneClique.rev_free
#print axioms MonotoneClique.rev_coeff
#print axioms MonotoneClique.compress_coeff
#print axioms MonotoneClique.moments_check
#print axioms MonotoneClique.witness_iff
