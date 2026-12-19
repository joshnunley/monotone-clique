import ConditionedTests
import Compression

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Plant -/

section
variable {V Y : Type} [Fintype V] {S T : Finset V} {A B : Finset Y}
    {W : Y → Finset V} {k m n w : ℕ}

abbrev Dye := Fin (2^23)
abbrev Splash (V : Type) := V → Dye

def exposure (S : Finset V) (z : Splash V) :=
  (2:ℝ)^(23*S.card) * flag (holds (mask 0 z) S)

theorem dye_law (S : Finset V) : avg (fun z : Splash V => flag (holds (mask 0 z) S)) =
    rho (23*S.card) := by
  have e := prescribed S (fun _ => (0 : Dye))
  unfold Dye at e
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← inv_pow] at e
  rw [rho,pow_mul,one_div]
  exact e

theorem expose_mean (S : Finset V) : avg (exposure S) = 1 := by
  unfold exposure
  rw [avg_mul,dye_law,rho_cancel]

theorem expose_pair (S T : Finset V) :
    avg (fun z => exposure S z * exposure T z) = (2:ℝ)^(23*(S ∩ T).card) := by
  have r (z : Splash V) :
      exposure S z * exposure T z =
      (2:ℝ)^(23*(S ∩ T).card)*exposure (S ∪ T) z := by
    have h : holds (mask 0 z) (S ∪ T) ↔ holds (mask 0 z) S ∧ holds (mask 0 z) T :=
      ⟨fun a => ⟨a.sub subset_union_left,a.sub subset_union_right⟩,fun a i u =>
        (mem_union.mp u).elim (a.1 i) (a.2 i)⟩
    unfold exposure
    rw [h,flag_and,mul_mul_mul_comm,← mul_assoc ((2:ℝ)^(23*(S ∩ T).card)),← pow_add,← pow_add,← mul_add,← mul_add,
      add_comm (S ∩ T).card,card_union_add_card_inter]
  simp_rw [r]
  rw [avg_mul,expose_mean,mul_one]

omit [Fintype V] in
theorem spread_near (sp : Spread (forceRate k) A W) (kp : 0 < k)
    (l : S.card ≤ k) :
    ∑ j ∈ A, (2:ℝ)^(23*(S ∩ W j).card) ≤ (1+1/2^20)*A.card := by
  have e := sp.overlap (D:=2^44) (by unfold forceRate;positivity) S (by unfold forceRate;omega)
  have t (j) : (2:ℝ)^(23*(S ∩ W j).card) ≤ 1+(↑((2:ℕ)^44):ℝ)^(S ∩ W j).card / 2^21 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    cases h : (S ∩ W j).card with
    | zero => norm_num
    | succ i =>
      apply le_add_of_nonneg_of_le (by norm_num)
      rw [le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (sum_le_sum (fun i _ => t i)).trans ?_
  rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  rw [add_mul,one_mul,mul_one,one_div,inv_mul_eq_div]
  apply add_le_add_right
  refine (div_le_div_of_nonneg_right e (by positivity)).trans ?_
  exact le_of_eq (by ring)

end

/-! ### Exposed -/

section
variable {V Y : Type} [Fintype V] {S T : Finset V} {A B : Finset Y}
    {W : Y → Finset V} {k m n w : ℕ}

def caught (W : Y → Finset V) (A : Finset Y) (z : Bit V) :=
  A.filter fun i => holds z (W i)

def haul (W : Y → Finset V) (A : Finset Y) (z : Splash V) :=
  ∑ i ∈ A, exposure (W i) z

omit [Fintype V] in
theorem haul_estimate (l : ∀ i ∈ A, (W i).card ≤ k) (z : Splash V) :
    haul W A z ≤ 2^(23*k)*(caught W A (mask 0 z)).card := by
  unfold haul caught
  rw [← count_flags,Finset.mul_sum]
  apply sum_le_sum
  intro i e
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (l i e))) (flag_nn _)

theorem haul_mean (W : Y → Finset V) (A : Finset Y) : avg (haul W A) = A.card := by
  unfold haul
  rw [avg_sum]
  simp [expose_mean]

theorem haul_square (sp : Spread (forceRate k) A W) (kp : 0 < k)
    (l : ∀ i ∈ A, (W i).card ≤ k) :
    avg (fun z => (haul W A z)^2) ≤ (1+1/2^20)*(A.card:ℝ)^2 := by
  simp only [haul,sq,sum_mul_sum]
  rw [avg_sum]
  refine (sum_le_sum (g:=fun _ => (1+1/2^20)*(A.card:ℝ)) ?_).trans_eq ?_
  · intro i e
    rw [avg_sum]
    simp_rw [expose_pair]
    exact spread_near sp kp (l i e)
  rw [sum_const,nsmul_eq_mul]
  ring

theorem haul_rich (sp : Spread (forceRate k) A W) (kp : 0 < k)
    (l : ∀ i ∈ A, (W i).card ≤ k) (b : A.Nonempty) :
    prob (fun z : Splash V => A.card > 2*2^(23*k)*(caught W A (mask 0 z)).card) ≤ rho 18 := by
  let P (z : Splash V) := A.card > 2*2^(23*k)*(caught W A (mask 0 z)).card
  have t (z) : (A.card:ℝ)^2*flag (P z) ≤
      4*((haul W A z)^2-2*A.card*haul W A z+(A.card:ℝ)^2) := by
    by_cases h : P z
    · rw [flag_yes h,mul_one]
      have e : (2:ℝ)*2^(23*k)*(caught W A (mask 0 z)).card < A.card := by exact_mod_cast h
      have w : 2*haul W A z ≤ (A.card:ℝ) := by linarith only [haul_estimate l z,e]
      nlinarith only [sq_nonneg ((A.card:ℝ) - 2*haul W A z),
        mul_le_mul_of_nonneg_left w (Nat.cast_nonneg A.card)]
    rw [flag_no h,mul_zero]
    nlinarith only [sq_nonneg ((A.card:ℝ)-haul W A z)]
  have h := avg_mono t
  rw [avg_mul,avg_mul,avg_add,avg_sub,avg_mul,haul_mean,avg_const] at h
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ)^2 by have := card_pos.mpr b;positivity)
  change _*avg (fun z => flag (P z)) ≤ _
  rw [rho]
  linarith only [h,haul_square sp kp l]

end

/-! ### Portion -/

section
variable {Y X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
    {B A : Finset Y} {r a b : ℝ} {P Q : X → Prop}

omit [Nonempty X] in
theorem prob_mono' (h : ∀ i, P i → Q i) : prob P ≤ prob Q :=
  avg_mono fun _ => flag_mono (h _)

omit [Nonempty X] in
theorem prob_union' (P Q : X → Prop) :
    prob (fun i => P i ∨ Q i) ≤ prob P + prob Q :=
  (avg_mono fun _ => flag_or _ _).trans_eq (avg_add _ _)

theorem prob_else (P : X → Prop) : prob (fun i => ¬P i) = 1-prob P := by
  have t (i) : flag (¬P i) = 1-flag (P i) := by by_cases v : P i <;> simp [v]
  unfold prob
  simp_rw [t]
  rw [avg_sub,avg_const]

omit [Nonempty X] [Nonempty Z] in
theorem prob_mixed (P : X → Prop) (f : X → Z → Prop)
    (h : a ≤ prob P) (e : 0 ≤ b) (g : ∀ x, P x → b ≤ prob (f x)) :
    a*b ≤ prob (fun z : X × Z => f z.1 z.2) := by
  rw [prob,avg_pair]
  refine (mul_le_mul_of_nonneg_right h e).trans ?_
  rw [prob,← avg_right]
  apply avg_mono
  intro x
  by_cases u : P x
  · rw [flag_yes u,one_mul]
    exact g x u
  rw [flag_no u,zero_mul]
  exact avg_nn fun _ => flag_nn _

theorem portion (n : A.Nonempty) (f : Y → X → Prop)
    (u : ∀ j ∈ A, prob (fun i => ¬f j i) ≤ r) :
    1-2*r ≤ prob (fun i => A.card ≤ 2*(A.filter fun j => f j i).card) := by
  let P (i) := A.card ≤ 2*(A.filter fun j => f j i).card
  have q (i) : (A.card:ℝ) * flag (¬P i) ≤ 2*∑ j ∈ A, flag (¬f j i) := by
    rw [count_flags]
    by_cases h : P i
    · rw [flag_no (not_not.mpr h),mul_zero]
      positivity
    rw [flag_yes h,mul_one]
    have := card_filter_add_card_filter_not (s:=A) (fun j => f j i)
    unfold P at h
    norm_cast
    refine le_trans (show A.card ≤ 2*(A.filter fun j => ¬f j i).card by omega) (le_of_eq ?_)
    congr 2
    ext; simp
  have t := avg_mono q
  rw [avg_mul,avg_mul,avg_sum] at t
  have l : (∑ j ∈ A, prob (fun i => ¬f j i)) ≤ ∑ _j ∈ A, r := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at l
  change _ * prob (fun i => ¬P i) ≤ _ at t
  rw [prob_else P] at t
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) by exact_mod_cast card_pos.mpr n)
  change _ ≤ _*prob P
  unfold prob at *
  linarith only [t,l]

theorem half_all {l : Y → Prop}
    (e : ∀ J ⊆ A, A.card ≤ 2*J.card → ∃ j ∈ J, l j) :
    A.card ≤ 2*(A.filter l).card := by
  by_contra! h
  have := card_filter_add_card_filter_not (s:=A) l
  obtain ⟨j,u,v⟩ := e (A.filter fun j => ¬l j) (filter_subset _ _) (by omega)
  exact (mem_filter.mp u).2 v

end

/-! ### Rain Size -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

include kp in
theorem rain_size : 256 ≤ bitsFor k ∧ 4096*(bitsFor k)^2 ≤ k := by
  let t := Nat.log 2 k
  have u : 256 ≤ t := Nat.le_log_of_pow_le (by decide) kp
  have e (i : ℕ) (h : 256 ≤ i) : 4096*(i+1)^2 ≤ 2^i := by
    induction i,h using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [pow_succ 2 i]
      nlinarith
  exact ⟨by unfold bitsFor; unfold t at u;omega,(e t u).trans (Nat.pow_log_le_self _ (by omega))⟩

include kp in
theorem rain_cost (h : d ≤ 40*bitsFor k) :
    2^d*(forceRate k)^d ≤ 2^k := by
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  change k < 2^(bitsFor k) at b
  have e : forceRate k ≤ 2^(60+bitsFor k) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ b.le
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨v,t⟩ := rain_size kp
  nlinarith [Nat.mul_le_mul_left (bitsFor k) h]

include p in
omit [Nonempty X] in
theorem Window.paid_size (b : Fintype.card Y ≤ 2^d*(forceRate k)^U.card*J.card)
    (o : U.card ≤ 4*k) (u : ∀ i ∈ J, holds (y i) U) : 24*U.card ≤ d+2 := by
  by_contra! n
  have a : (Fintype.card Y:ℝ) ≤ 2^d*massAt k U J := by
    unfold massAt; rw [← mul_assoc]; exact_mod_cast b
  have t := p.sparse_bound o u
  have e := rho_antitone (show d+3 ≤ 24*U.card by omega)
  rw [rho_add] at e
  have f := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2^d by positivity)
  rw [← mul_assoc,rho_cancel,one_mul,show rho 3=1/8 by norm_num [rho]] at f
  have g := a.trans (mul_le_mul_of_nonneg_left t (by positivity))
  have h : (0:ℝ) < Fintype.card Y := by positivity
  linarith only [g,h,mul_le_mul_of_nonneg_right f h.le]

def plentiful (d : ℕ) (A : Finset Y) := Fintype.card Y ≤ 2^d*A.card

omit [Nonempty Y] in
theorem plentiful.more (u : plentiful d A) (e : A.card ≤ 2*B.card) :
    plentiful (d+1) B := by
  unfold plentiful
  rw [pow_succ,mul_assoc]
  exact u.trans (Nat.mul_le_mul_left _ e)

theorem plentiful.exists (u : plentiful d A) : A.Nonempty := by
  by_contra! e
  have h := Fintype.card_pos (α:=Y)
  unfold plentiful at u
  rw [e,card_empty,mul_zero] at u
  omega

end

/-! ### Nuclei -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

def numerous (k : ℕ) (W : Y → Finset V) (A : Finset Y) (z : Bit V) :=
  plentiful (25*k) (caught W A z)

def nucleus (k : ℕ) (W : Y → Finset V) (A : Finset Y) (S : Finset V) :=
  prob (fun z : Splash V => ¬numerous k W A (fun v => v ∈ S ∨ mask 0 z v)) ≤ rho 18

include p kp in
omit [Nonempty X] in
theorem Window.nucleus (l : ∀ j ∈ A, (W j).card ≤ k)
    (f : ∀ j ∈ A, holds (y j) (W j)) (h : J ⊆ A)
    (b : plentiful d J) (o : d ≤ 40*bitsFor k) :
    ∃ i ∈ J, ∃ T ⊆ W i, MonotoneClique.nucleus k W A T := by
  obtain ⟨S,L,g,u,_,v,a,c,z⟩ := dense_core (Z:=W) (k:=k) (U:=∅) (forceRate k)
    b.exists (fun i t => l i (h t)) (by simp)
  obtain ⟨i,t⟩ := g
  have e := (show Fintype.card Y ≤ 2^d*J.card from b).trans (Nat.mul_le_mul_left _ c)
  rw [← mul_assoc] at e
  have q := p.paid_size e (by omega) (fun i r => (f i (h (u r))).sub (a i r))
  have j : S.card ≤ d := by omega
  have y1 : Fintype.card Y ≤ 2^k*L.card := by
    refine e.trans (Nat.mul_le_mul_right _ (le_trans ?_ (rain_cost kp o)))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold forceRate;positivity) j)
  have m := haul_rich z (by omega) (fun i w => (card_le_card sdiff_subset).trans
    (l i (h (u w)))) (show L.Nonempty from ⟨i,t⟩)
  refine ⟨i,u t,S,a _ t,(prob_mono' ?_).trans m⟩
  intro x' hx
  by_contra! c
  apply hx
  have w : caught (fun i => W i \ S) L (mask 0 x') ⊆
      caught W A (fun v => v ∈ S ∨ mask 0 x' v) := by
    intro i r
    obtain ⟨iL,d⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨h (u iL),fun v l =>
      or_iff_not_imp_left.mpr fun n => d _ (mem_sdiff.mpr ⟨l,n⟩)⟩
  unfold numerous plentiful
  refine (y1.trans (Nat.mul_le_mul_left _ c)).trans ?_
  rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (card_le_card w)

end

/-! ### Dye Rate -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {R k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

omit [Fintype Y] [Nonempty Y] in
theorem splash_hit (z : Spread R A W) (n : A.Nonempty) (l : ∀ i ∈ A, (W i).card < 2^w)
    (p : 0 < w) (r : 2^35*w ≤ R) :
    avg (fun y => flag (¬accepts W A (mask (0 : Dye) y))) ≤ rho (8*w) := by
  let D := Fin (2^27*w)
  have : Nonempty D := Fin.pos_iff_nonempty.mp (by positivity)
  have y : Stage W A w R A.card := ⟨l,z,le_add_of_nonneg_right (by positivity)⟩
  have m : 10*w * Fintype.card Dye ≤ Fintype.card D := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  have b : 256 * Fintype.card D ≤ R := by
    rw [Fintype.card_fin]
    omega
  let c := Classical.arbitrary D
  refine (mask_rate c _ _ m).trans ((y.repeat c b (card_pos.mpr n) (10*w)).trans_eq ?_)
  rw [leftOver,show 10*w = 2*w+8*w by omega,pow_add,← mul_assoc,← rho]
  rw [show (4:ℝ)^w = 2^(2*w) by rw [pow_mul]; norm_num,rho_cancel,one_mul]
  rfl


theorem force_dye (p : 0 < k) : k*(2^35*bitsFor k)^2 ≤ (forceRate k)^2 := by
  have u : bitsFor k ^ 2 ≤ 4*k := (bits_sq _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ p.ne'))
  unfold forceRate
  rw [mul_pow]
  exact (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ u)).trans
    (by linarith [Nat.zero_le (k^2)])
include p kp in
omit [Nonempty X] in
theorem Window.dye_size (b : Fintype.card Y ≤ 2^d*(2^35*bitsFor k)^S.card*J.card)
    (o : S.card ≤ k) (u : ∀ i ∈ J, holds (y i) S) (e : d ≤ 40*bitsFor k)
    (v : d ≤ 18 ∨ 128 ≤ r) : S.card ≤ r := by
  have l : 2^35*bitsFor k ≤ forceRate k := by
    have : bitsFor k ≤ k := Nat.log_lt_self _ (by omega)
    unfold forceRate
    exact Nat.mul_le_mul (by decide) this
  have c := b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))
  have a := p.paid_size c (by omega) u
  rcases v with v|v
  · omega
  by_contra! z
  have t : forceRate k ^ S.card * J.card ≤ Fintype.card Y := by
    have h := p.sparse_bound (by omega : S.card ≤ 4*k) u
    have r := rho_antitone (show 2 ≤ 24*S.card by omega)
    rw [show rho 2 = 1/4 by norm_num [rho]] at r
    unfold massAt at h
    have q : (forceRate k:ℝ)^S.card*J.card ≤ Fintype.card Y :=
      by linarith only [h,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (Fintype.card Y)),
        Nat.cast_nonneg (α:=ℝ) (Fintype.card Y)]
    exact_mod_cast q
  have g : k^S.card ≤ (2^d)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (Fintype.card Y)^2 by positivity)
    calc
      _ ≤ k^S.card * (2^d*(2^35*bitsFor k)^S.card*J.card)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
      _ = (2^d)^2 * (k*(2^35*bitsFor k)^2)^S.card * J.card^2 := by
        rw [mul_pow k,← pow_mul (2^35*bitsFor k),mul_comm 2 S.card,pow_mul]; ring
      _ ≤ (2^d)^2 * ((forceRate k)^2)^S.card * J.card^2 := by gcongr;exact force_dye (by omega)
      _ = (2^d)^2*(forceRate k^S.card * J.card)^2 := by ring
      _ ≤ _ := by gcongr
  have j := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show k ≠ 0 by omega)) S.card
  have h := j.trans g
  rw [← pow_mul,← pow_mul] at h
  have i := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  have m := Nat.mul_le_mul_left (Nat.log 2 k) (show 128 ≤ S.card by omega)
  have := (rain_size kp).1
  unfold bitsFor at *
  omega

end

/-! ### Powder -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

def blend {X : Type} (f g : Bit X) : Bit X := fun i => f i ∨ g i

def pairMask (z : Splash V × Splash V) := blend (mask 0 z.1) (mask 0 z.2)

def yields (r : ℕ) := rho (23*r)*(1-1/2^12)

include p kp in
omit [Nonempty X] in
theorem Window.powder (l : ∀ i ∈ A, (W i).card ≤ k)
    (f : ∀ j ∈ A, holds (y j) (W j))
    (b : plentiful d A) (e : d ≤ 40*bitsFor k) (v : d ≤ 18 ∨ 128 ≤ r) :
    yields r ≤ prob (fun z => accepts W A (pairMask z)) := by
  obtain ⟨S,L,g,u,_,o,a,c,z⟩ := dense_core (Z:=W) (k:=k) (U:=∅)
    (2^35*bitsFor k) b.exists l (by simp)
  have j := (show Fintype.card Y ≤ 2^d*A.card from b).trans (Nat.mul_le_mul_left _ c)
  rw [← mul_assoc] at j
  have s := p.dye_size kp j o (fun i t => (f i (u t)).sub (a _ t)) e v
  have w := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have h := splash_hit z g (fun i t => (card_le_card sdiff_subset).trans_lt
    ((l _ (u t)).trans_lt w)) (Nat.succ_pos _) le_rfl
  refine prob_mixed (f:=fun x y => accepts W A (pairMask (x,y)))
    (fun x => holds (mask 0 x) S) ((rho_antitone (Nat.mul_le_mul_left 23 s)).trans_eq
      (dye_law S).symm) (by norm_num) ?_
  intro x' hx
  have u' := (show prob (fun z : Splash V =>
      ¬accepts (fun i => W i \ S) L (mask 0 z)) ≤ _ from h)
  rw [prob_else] at u'
  refine le_trans ?_ (prob_mono' (P:=fun z : Splash V =>
      accepts (fun i => W i \ S) L (mask 0 z)) ?_)
  · have t := rho_antitone (show 12 ≤ 8*(Nat.log 2 k + 1) from by
      have := (rain_size kp).1;unfold bitsFor at this;omega)
    rw [show rho 12=1/2^12 by norm_num [rho]] at t
    linarith only [t,u']
  rintro _ ⟨i,b,d⟩
  exact ⟨i,u b,fun v g => or_iff_not_imp_left.mpr fun n => d _ (mem_sdiff.mpr
    ⟨g,fun w => n (hx v w)⟩)⟩

end

/-! ### Flow -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

abbrev Trio (V : Type) := Splash V × Splash V × Splash V

def tripleMask (z : Trio V) := blend (mask 0 z.1) (pairMask z.2)

def gives (r : ℕ) := (1-1/2^12)*yields r

include p kp in
omit [Nonempty X] in
theorem Window.flow (l : ∀ i ∈ A, (W i).card ≤ k)
    (f : ∀ j ∈ A, holds (y j) (W j))
    (b : plentiful d A) (e : d+2 ≤ 40*bitsFor k) (v : d+2 ≤ 18 ∨ 128 ≤ r) :
    gives r ≤ prob (fun z => numerous k W A (tripleMask z)) := by
  let ok (i : Y) := ∃ T ⊆ W i, MonotoneClique.nucleus k W A T
  let L := A.filter ok
  have a : plentiful (d+1) L := by
    apply b.more
    refine le_trans (half_all (l:=ok) (fun _ u z => p.nucleus kp l f u (b.more z) (by omega))) (le_of_eq ?_)
    congr 2
    ext; simp [L]
  have s : L ⊆ A := filter_subset _ _
  have t (j : Y) : ∃ T, j ∈ L → T ⊆ W j ∧ MonotoneClique.nucleus k W A T := by
    by_cases u : j ∈ L
    · obtain ⟨T,m,h⟩ := (mem_filter.mp u).2
      exact ⟨T,fun _ => ⟨m,h⟩⟩
    exact ⟨∅,fun e => (u e).elim⟩
  choose T h using t
  let g (j : Y) (z : Splash V) := numerous k W A (fun v => v ∈ T j ∨ mask 0 z v)
  have q := portion (r:=rho 18) a.exists g (fun j t => (h j t).2)
  refine prob_mixed (f:=fun u v => numerous k W A (tripleMask (u,v))) _
    ((show (1:ℝ)-1/2^12 ≤ 1-2*rho 18 by norm_num [rho]).trans q)
    (by unfold yields;exact mul_nonneg (rho_pos _).le (by norm_num)) ?_
  intro z hz
  have y' := a.more hz
  have sub : (L.filter fun i => g i z) ⊆ L := filter_subset _ _
  refine (p.powder kp (W:=T)
    (fun i b => (card_le_card (h i (sub b)).1).trans (l i (s (sub b))))
    (fun i b => (f i (s (sub b))).sub (h i (sub b)).1) y' e v).trans (prob_mono' ?_)
  rintro w ⟨j,u,d'⟩
  have r' : numerous k W A (fun v => v ∈ T j ∨ mask 0 z v) := (mem_filter.mp u).2
  refine le_trans r' (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i a'
  obtain ⟨k',b'⟩ := mem_filter.mp a'
  exact mem_filter.mpr ⟨k',fun v t => (b' v t).elim (fun t => .inr (d' _ t)) Or.inl⟩

end

end MonotoneClique

#print axioms MonotoneClique.dye_law
#print axioms MonotoneClique.expose_mean
#print axioms MonotoneClique.expose_pair
#print axioms MonotoneClique.spread_near
#print axioms MonotoneClique.haul_estimate
#print axioms MonotoneClique.haul_mean
#print axioms MonotoneClique.haul_square
#print axioms MonotoneClique.haul_rich
#print axioms MonotoneClique.prob_mono'
#print axioms MonotoneClique.prob_union'
#print axioms MonotoneClique.prob_else
#print axioms MonotoneClique.prob_mixed
#print axioms MonotoneClique.portion
#print axioms MonotoneClique.half_all
#print axioms MonotoneClique.rain_size
#print axioms MonotoneClique.rain_cost
#print axioms MonotoneClique.Window.paid_size
#print axioms MonotoneClique.plentiful.more
#print axioms MonotoneClique.plentiful.exists
#print axioms MonotoneClique.Window.nucleus
#print axioms MonotoneClique.splash_hit
#print axioms MonotoneClique.force_dye
#print axioms MonotoneClique.Window.dye_size
#print axioms MonotoneClique.Window.powder
#print axioms MonotoneClique.Window.flow
