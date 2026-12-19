import Polynomials
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Linearized -/

section
open Polynomial
variable {F Ω : Type} [Field F] {h m n s t : ℕ} {P : Polynomial F}

def tailSum (h : ℕ) (c : ℕ → F) :=
  ∑ i ∈ range h, C (c i) * X^(2^i)

def Linearized (h : ℕ) (P : Polynomial F) :=
  (∃ c, P = X^(2^h) + tailSum h c) ∧
  ∀ x y, P.eval (x+y) = P.eval x + P.eval y

theorem linear_zero : Linearized 0 (X : Polynomial F) := by
  exact ⟨⟨fun _ => 0,by simp [tailSum]⟩,by simp⟩

def liftRight (c : ℕ → F) (i : ℕ) := if i = 0 then 0 else c (i-1)^2

def closeTail (h : ℕ) (c : ℕ → F) (i : ℕ) := if i = h then 1 else c i

theorem tail_close (h : ℕ) (c : ℕ → F) :
    tailSum (h+1) (closeTail h c) = X^(2^h) + tailSum h c := by
  rw [tailSum,sum_range_succ,add_comm]
  simp only [closeTail,if_true,map_one,one_mul]
  congr 1
  exact sum_congr rfl fun i hi => by rw [if_neg (mem_range.mp hi).ne]

theorem tail_combine (a : F) (c d : ℕ → F) (h : ℕ) :
    tailSum h c + C a * tailSum h d = tailSum h (fun j => c j + a*d j) := by
  simp only [tailSum,mul_sum,map_add,map_mul,add_mul,mul_assoc,sum_add_distrib]

variable [CharP F 2]

theorem tail_square (h : ℕ) (c : ℕ → F) :
    tailSum (h+1) (liftRight c) = tailSum h c ^ 2 := by
  rw [tailSum,sum_range_succ',tailSum,sum_pow_char]
  simp only [liftRight,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,if_true,map_zero,
    zero_mul,add_zero,mul_pow,← pow_mul,← map_pow,show ∀ n : ℕ, (2:ℕ)^(n+1) = 2^n*2 from fun n => pow_succ 2 n]

theorem Linearized.next (a : Linearized h P) (b : F) :
    Linearized (h+1) (P^2+C b*P) := by
  refine ⟨?_,?_⟩
  · obtain ⟨c,rfl⟩ := a.1
    refine ⟨fun j => liftRight c j + b*closeTail h c j,?_⟩
    rw [← tail_combine,tail_close,tail_square,add_pow_char _ _ 2,← pow_mul,
      pow_succ 2 h,add_assoc]
  intro x y
  simp only [eval_add,eval_pow,eval_mul,eval_C,a.2,add_pow_char _ _ 2]
  ring

end

/-! ### Dyadic -/

section
open Polynomial
variable {F Ω : Type} [Field F] {h m n s t : ℕ} {P : Polynomial F}

theorem half_tail (c : ℕ → F) (h : ℕ) : Fits (2^h/2+1) (tailSum h c) := by
  refine fits_sum (range h) fun i hi j u => ?_
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (mem_range.mp hi)
  rw [pow_succ] at a
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem small_tail (c : ℕ → F) (h : ℕ) : Fits (2^h) (tailSum h c) :=
  (half_tail c h).more (by have : 0 < 2^h := pow_pos (by decide) h; omega)

theorem Linearized.monic (g : Linearized h P) : P.Monic := by
  obtain ⟨c,rfl⟩ := g.1
  exact monic_X_pow_add ((degree_lt_iff_coeff_zero _ _).mpr (small_tail c h))

theorem Linearized.degree (g : Linearized h P) : P.natDegree = 2^h := by
  obtain ⟨c,rfl⟩ := g.1
  have w := small_tail c h
  have l : (tailSum h c).natDegree < 2^h := by
    have z : 0 < 2^h := by positivity
    have u : (tailSum h c).natDegree ≤ 2^h-1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i e => w i (by omega)
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact l),natDegree_X_pow]

theorem Linearized.direction [Fintype F] (g : Linearized h P) (e : 2^h < Fintype.card F) :
    ∃ a, P.eval a ≠ 0 := by
  by_contra! t
  have b : univ ⊆ P.roots.toFinset :=
    fun x _ => Multiset.mem_toFinset.mpr ((mem_roots g.monic.ne_zero).mpr (t x))
  have w := (card_le_card b).trans (P.roots.toFinset_card_le.trans P.card_roots')
  rw [card_univ,g.degree] at w
  omega

theorem Linearized.zero (g : Linearized h P) : P.eval 0 = 0 := by
  have a := g.2 0 0
  rw [add_zero] at a
  exact (add_eq_left.mp a.symm)

def translatePoly (Ω : Type) (P : Polynomial F) (s : F) :=
  (P + C (P.eval s)).map (Pi.constRingHom Ω F)

theorem Linearized.split [CharP F 2] (g : Linearized h P) (a b : F) :
    translatePoly Ω (P^2 + C (P.eval a)*P) b =
      translatePoly Ω P b * translatePoly Ω P (b+a) := by
  unfold translatePoly
  rw [← Polynomial.map_mul]
  congr 1
  rw [eval_add,eval_pow,eval_mul,eval_C,g.2,map_add,map_pow,map_mul,map_add]
  have e := CharTwo.add_self_eq_zero (P * C (P.eval b))
  linear_combination -e

end

/-! ### Sparse Modulus -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {h : ℕ} {M L : Polynomial (Ω → F)}

def Slim (h : ℕ) (L : Polynomial (Ω → F)) :=
  Fits (2^h/2+1) L ∧ ∀ {A : Wires Ω F} {p : Polynomial (Ω → F)},
    taps p ⊆ A → ∀ i, Emit A ((L*p).coeff i) (h*2+2)

def Splitter (h : ℕ) (M : Polynomial (Ω → F)) :=
  ∃ L, M = X^(2^h) + L ∧ Slim h L

theorem lifted_small (c : ℕ → F) (b : F) :
    Fits (2^h/2+1) ((tailSum h c + C b).map (Pi.constRingHom Ω F)) := by
  intro i l
  rw [coeff_map,coeff_add,half_tail _ _ _ l,coeff_C,if_neg (show i ≠ 0 from Nat.ne_of_gt ((Nat.succ_pos _).trans_le l)),zero_add,map_zero]

theorem tail_wire (c : ℕ → F) (b : F) (z : taps p ⊆ A) (i : ℕ) :
    Emit A ((((tailSum h c + C b).map (Pi.constRingHom Ω F))*p).coeff i) (h*2+2) := by
  let f (j : ℕ) := scalars F Ω (c j) * X^(2^j)
  have g (j : ℕ) : Emit A ((f j*p).coeff i) 1 := by
    rw [show f j = C (Pi.constRingHom Ω F (c j)) * X^(2^j) from rfl,
      mul_assoc,mul_comm _ p,coeff_C_mul]
    exact emit_scale (emit_shift z _) _
  have u := emit_sum (range h) (w:=fun j => (f j*p).coeff i) (fun j _ => g j)
  have e : Emit A (((∑ j ∈ range h, f j)*p).coeff i) (h*2) := by
    rw [card_range] at u
    rw [sum_mul,finsetSum_coeff]
    exact u.congr fun x => (Finset.sum_apply x _ _).symm
  rw [Polynomial.map_add,Polynomial.map_C,add_mul,coeff_add,coeff_C_mul]
  have k : (tailSum h c).map (Pi.constRingHom Ω F) = ∑ j ∈ range h, f j := by
    simp only [tailSum,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,f,scalars,RingHom.comp_apply]
  rw [k]
  exact e.plus (emit_scale (tap_le z _) _)

theorem Linearized.splitter {P : Polynomial F} (a : Linearized h P) (s : F) :
    Splitter h (translatePoly Ω P s) := by
  obtain ⟨c,hc⟩ := a.1
  refine ⟨_,?_,lifted_small c (P.eval s),fun z i => tail_wire c (P.eval s) z i⟩
  rw [translatePoly,hc,add_assoc,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X]

theorem Slim.small (a : Slim h L) : Fits (2^h) L := by
  have : 0 < 2^h := by positivity
  exact a.1.more (by omega)

end

/-! ### Folding -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {h : ℕ} {M L : Polynomial (Ω → F)}

theorem Fits.sub (a : Fits n p) (b : Fits n q) : Fits n (p-q) := by
  intro i k
  rw [coeff_sub,a i k,b i k,sub_zero]

theorem split_halves (w : Fits (2*n) p) :
    block p n 0 + block p n 1 * X^n = p := by
  have g := expand_blocks p n 2
  rw [w.expand] at g
  simpa [sum_range_succ] using g

def foldHigh (n : ℕ) (L p : Polynomial (Ω → F)) := block p n 0 - L * block p n 1

theorem fold_dvd (w : Fits (2*n) p) (L : Polynomial (Ω → F)) :
    X^n+L ∣ p - foldHigh n L p := by
  refine ⟨block p n 1,?_⟩
  unfold foldHigh
  have a := split_halves w
  linear_combination -a

theorem fold_length {r : ℕ} (g : Fits (r+1) L) (w : Fits (n+m) p)
    (a : n ≤ t) (b : m+r ≤ t) : Fits t (foldHigh n L p) := by
  have e : Fits m (block p n 1) := by
    intro i hi
    rw [block,series_coeff,one_mul]
    split
    · exact w _ (by omega)
    rfl
  exact ((series_fits _ _).more a).sub ((g.mul e).more (by omega))

theorem tap_block (g : taps p ⊆ A) (n j : ℕ) : Steps A (taps (block p n j)) 0 := by
  simpa only [block,Nat.mul_zero] using
    (series_cost (f:=fun i => p.coeff (j*n+i)) (n:=n) (fun i _ => tap_le g _))

theorem fold_cost (a : Slim h L) (g : taps p ⊆ A) (fit : Fits t (foldHigh n L p)) :
    Steps A (taps (foldHigh n L p)) (t*(h*2+4)) := by
  have w := (tap_block g n 0).both (tap_block g n 1)
  rw [← zero_add (t*(h*2+4))]
  refine w.next (taps_cost fit ?_)
  intro i _
  rw [foldHigh,coeff_sub]
  have y : Emit (taps (block p n 0) ∪ taps (block p n 1))
      ((block p n 0).coeff i) 0 := tap_le Set.subset_union_left _
  have k := y.diff (a.2 Set.subset_union_right i)
  rw [zero_add] at k
  exact k

theorem Splitter.reduce (a : Splitter h M) (g : taps p ⊆ A) (w : Fits (2*2^h) p) :
    ∃ u, Fits (2^h) u ∧ M ∣ p-u ∧ Steps A (taps u) ((2*2^h+2^h)*(h*2+4)) := by
  obtain ⟨L,rfl,b⟩ := a
  let n := 2^h
  have y : Fits (n+n/2) (foldHigh n L p) :=
    fold_length b.1 (m:=n) (w.more (by unfold n; omega)) (Nat.le_add_right _ _) le_rfl
  have z : Fits n (foldHigh n L (foldHigh n L p)) :=
    fold_length b.1 y le_rfl (by unfold n; omega)
  have e : Fits (2*2^h) (foldHigh n L p) := y.more (by unfold n; omega)
  refine ⟨_,z,?_,?_⟩
  · have d := dvd_add (fold_dvd w L) (fold_dvd e L)
    rw [sub_add_sub_cancel] at d
    exact d
  rw [add_mul]
  exact (fold_cost b g e).next (fold_cost b Set.Subset.rfl z)

end

/-! ### Reconstruction -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {h : ℕ} {M L : Polynomial (Ω → F)}

def scaledDiff (c : F) (p q : Polynomial (Ω → F)) :=
  scalars F Ω (c⁻¹) * (p-q)

def joined (c : F) (M p q : Polynomial (Ω → F)) := p + M*scaledDiff c p q

theorem scaled_left (p q : Polynomial (Ω → F)) {c : F} (a : c ≠ 0) :
    scalars F Ω c * scaledDiff c p q = p-q := by
  rw [scaledDiff,← mul_assoc,← map_mul,mul_inv_cancel₀ a,map_one,one_mul]

theorem coprime_shift (M : Polynomial (Ω → F)) {c : F} (a : c ≠ 0) :
    IsCoprime M (M + scalars F Ω c) := by
  refine ⟨-(scalars F Ω (c⁻¹)),scalars F Ω (c⁻¹),?_⟩
  calc
    _ = scalars F Ω (c⁻¹) * scalars F Ω c := by ring
    _ = 1 := by rw [← map_mul,inv_mul_cancel₀ a,map_one]

theorem join_mod {c : F} (a : c ≠ 0) {w : Polynomial (Ω → F)}
    (u : M ∣ w-p) (v : M + scalars F Ω c ∣ w-q) :
    M*(M + scalars F Ω c) ∣ w - joined c M p q := by
  apply (coprime_shift M a).mul_dvd
  · rw [joined,← sub_sub]
    exact dvd_sub u (dvd_mul_right _ _)
  have e : w - joined c M p q = w - q - (M + scalars F Ω c)*scaledDiff c p q := by
    rw [joined,add_mul,scaled_left p q a]
    ring
  rw [e]
  exact dvd_sub v (dvd_mul_right _ _)

theorem diff_cost (c : F) (a : taps p ⊆ A) (b : taps q ⊆ A) (u : Fits n p) (v : Fits n q) :
    Fits n (scaledDiff c p q) ∧ Steps A (taps (scaledDiff c p q)) (n*3) := by
  have g : Fits n (scaledDiff c p q) := (u.sub v).scale _
  refine ⟨g,taps_cost g ?_⟩
  intro i _
  rw [scaledDiff,scalars,RingHom.comp_apply,coeff_C_mul,coeff_sub]
  exact emit_scale ((tap_le a i).diff (tap_le b i)) _

theorem split_linear (w : Splitter h M) (g : taps p ⊆ A) (e : taps q ⊆ A)
    (u : Fits (2^h) p) (v : Fits (2^h) q) :
    Fits (2*2^h) (p + M*q) ∧ Steps A (taps (p + M*q)) (2*2^h*(h*2+4)) := by
  obtain ⟨L,rfl,b⟩ := w
  have f : Fits (2^h+1) ((X:Polynomial (Ω → F))^(2^h)) := by
    intro i l
    rw [coeff_X_pow,if_neg (by omega)]
  have y : Fits (2*2^h) (p + (X^(2^h)+L)*q) :=
    (u.more (by omega)).add (((f.add (b.small.more (by omega))).mul v).more (by omega))
  refine ⟨y,taps_cost y ?_⟩
  intro i _
  rw [coeff_add,add_mul,mul_comm (X^_) q,coeff_add]
  have z := (tap_le g i).plus ((emit_shift (k:=2^h) e i).plus (b.2 e i))
  rw [zero_add,zero_add] at z
  exact z

theorem join_cost {c : F} (w : Splitter h M)
    (a : taps p ⊆ A) (b : taps q ⊆ A) (u : Fits (2^h) p) (v : Fits (2^h) q) :
    Fits (2*2^h) (joined c M p q) ∧
    Steps A (taps (joined c M p q)) (2^h*3+2*2^h*(h*2+4)) := by
  obtain ⟨r,z⟩ := diff_cost c a b u v
  obtain ⟨k,t⟩ := split_linear w (a.trans Set.subset_union_left)
    Set.subset_union_right u r
  exact ⟨k,z.seq t⟩

end

/-! ### Transform -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {h : ℕ} {M L : Polynomial (Ω → F)}

def fftCost (h : ℕ) := 2^h*32*(h+1)^2

def pieceCost (h : ℕ) := 2*((2*2^h+2^h)*(h*2+4)) + fftCost h

def ModTimes (h : ℕ) (M : Polynomial (Ω → F)) :=
  ∀ {p q : Polynomial (Ω → F)} {A : Wires Ω F}, Fits (2^h) p → Fits (2^h) q →
    taps p ⊆ A → taps q ⊆ A →
      ∃ v, Fits (2^h) v ∧ M ∣ p*q-v ∧ Steps A (taps v) (fftCost h)

theorem mod_base (M : Polynomial (Ω → F)) : ModTimes 0 M := by
  intro p q A hp hq a b
  rw [pow_zero] at *
  exact ⟨p*q,hp.mul hq,by simp,(one_cost hp hq a b).weaken (by decide)⟩

theorem ModTimes.part (w : ModTimes h M) (u : Splitter h M)
    (hp : Fits (2*2^h) p) (hq : Fits (2*2^h) q) (a : taps p ⊆ A) (b : taps q ⊆ A) :
    ∃ v, Fits (2^h) v ∧ M ∣ p*q-v ∧ Steps A (taps v) (pieceCost h) := by
  obtain ⟨x,l,g,c⟩ := u.reduce a hp
  obtain ⟨y,r,k,d⟩ := u.reduce b hq
  obtain ⟨v,i,j,z⟩ := w l r (A:=taps x ∪ taps y) Set.subset_union_left Set.subset_union_right
  refine ⟨v,i,?_,by rw [pieceCost,two_mul]; exact (c.both d).next z⟩
  rw [show p*q-v = (p-x)*q + x*(q-y) + (x*y-v) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_right k _)) j

theorem fft_budget (h : ℕ) :
    pieceCost h + pieceCost h + (2^h*3+2*2^h*(h*2+4)) ≤ fftCost (h+1) := by
  simp only [pieceCost,fftCost,pow_succ 2 h]
  linarith only [Nat.zero_le (2^h),Nat.zero_le (2^h*h)]

theorem ModTimes.pair (w : ModTimes h M) (u : Splitter h M)
    {c : F} (a : c ≠ 0) (z : ModTimes h (M + scalars F Ω c))
    (e : Splitter h (M + scalars F Ω c)) :
    ModTimes (h+1) (M*(M + scalars F Ω c)) := by
  intro p q A hp hq g k
  rw [pow_succ'] at hp hq ⊢
  obtain ⟨x,l,v,d⟩ := w.part u hp hq g k
  obtain ⟨y,r,s,o⟩ := z.part e hp hq g k
  obtain ⟨i,j⟩ := join_cost (c:=c) (A:=taps x ∪ taps y)
    u Set.subset_union_left Set.subset_union_right l r
  exact ⟨_,i,join_mod a v s,((d.both o).next j).weaken (fft_budget h)⟩

end

/-! ### Fast Product -/

section
open Polynomial
variable {F Ω I : Type} [Field F] {A B : Wires Ω F}
  {p q : Polynomial (Ω → F)} {m n s t : ℕ}
variable {h : ℕ} {M L : Polynomial (Ω → F)}

theorem Linearized.shift {P : Polynomial F} (w : Linearized h P) (a b : F) :
    translatePoly Ω P (b+a) = translatePoly Ω P b + scalars F Ω (P.eval a) := by
  rw [translatePoly,translatePoly,w.2,map_add,← add_assoc,Polynomial.map_add,
    Polynomial.map_C]
  rfl

theorem fft_scheme [CharP F 2] [Fintype F] (many : 2^h ≤ Fintype.card F) :
    ∃ P : Polynomial F, Linearized h P ∧ ∀ b, ModTimes h (translatePoly Ω P b) := by
  induction h with
  | zero => exact ⟨X,linear_zero,fun _ => mod_base _⟩
  | succ h ih =>
    have l : 2^h < Fintype.card F :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self h)) many
    obtain ⟨P,g,u⟩ := ih l.le
    obtain ⟨a,v⟩ := g.direction l
    refine ⟨_,g.next (P.eval a),fun b => ?_⟩
    rw [g.split,g.shift]
    exact ModTimes.pair (u b) (g.splitter _) v
      (by rw [← g.shift]; exact u _) (by rw [← g.shift]; exact g.splitter _)

theorem Linearized.force [Nonempty Ω] {P : Polynomial F} (w : Linearized h P)
    (l : Fits (2^h) p) (d : translatePoly Ω P 0 ∣ p) : p = 0 := by
  rw [translatePoly,w.zero,map_zero,add_zero] at d
  obtain ⟨u,rfl⟩ := d
  by_cases e : u = 0
  · rw [e,mul_zero]
  let f := Pi.constRingHom Ω F
  have a := (w.monic.map f).natDegree_mul' e
  rw [w.monic.natDegree_map,w.degree] at a
  have i : (P.map f * u).natDegree ≤ 2^h-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j k
    exact l j (by omega)
  have z : 0 < 2^h := by positivity
  omega

theorem fft_product [CharP F 2] [Fintype F] [Nonempty Ω]
    (many : 2^(h+1) ≤ Fintype.card F) :
    Times F Ω (2^h) (fftCost (h+1)) := by
  obtain ⟨P,w,u⟩ := fft_scheme (Ω:=Ω) many
  intro p q A hp hq a b
  have e : 2^h ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v,i,j,z⟩ := u 0 (hp.more e) (hq.more e) a b
  have k := w.force (((hp.mul hq).more (by rw [pow_succ']; omega)).sub i) j
  rw [sub_eq_zero.mp k]
  exact z

end

end MonotoneClique

#print axioms MonotoneClique.linear_zero
#print axioms MonotoneClique.tail_close
#print axioms MonotoneClique.tail_combine
#print axioms MonotoneClique.tail_square
#print axioms MonotoneClique.Linearized.next
#print axioms MonotoneClique.half_tail
#print axioms MonotoneClique.small_tail
#print axioms MonotoneClique.Linearized.monic
#print axioms MonotoneClique.Linearized.degree
#print axioms MonotoneClique.Linearized.direction
#print axioms MonotoneClique.Linearized.zero
#print axioms MonotoneClique.Linearized.split
#print axioms MonotoneClique.lifted_small
#print axioms MonotoneClique.tail_wire
#print axioms MonotoneClique.Linearized.splitter
#print axioms MonotoneClique.Slim.small
#print axioms MonotoneClique.Fits.sub
#print axioms MonotoneClique.split_halves
#print axioms MonotoneClique.fold_dvd
#print axioms MonotoneClique.fold_length
#print axioms MonotoneClique.tap_block
#print axioms MonotoneClique.fold_cost
#print axioms MonotoneClique.Splitter.reduce
#print axioms MonotoneClique.scaled_left
#print axioms MonotoneClique.coprime_shift
#print axioms MonotoneClique.join_mod
#print axioms MonotoneClique.diff_cost
#print axioms MonotoneClique.split_linear
#print axioms MonotoneClique.join_cost
#print axioms MonotoneClique.mod_base
#print axioms MonotoneClique.ModTimes.part
#print axioms MonotoneClique.fft_budget
#print axioms MonotoneClique.ModTimes.pair
#print axioms MonotoneClique.Linearized.shift
#print axioms MonotoneClique.fft_scheme
#print axioms MonotoneClique.Linearized.force
#print axioms MonotoneClique.fft_product
