import Simultaneous
import ConditionedTests

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Payable -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V} {D : Finset (Family V)}

theorem dye_avoid_cost (n : ℕ) :
    (2^23+(n:ℝ))*(1-((2:ℝ)^23)⁻¹)^n ≤ 2^23 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n,Nat.cast_add_one,← mul_assoc,mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)) ih
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem dye_avoid (S : Finset V) :
    avg (fun y : Splash V => flag (∀ i ∈ S, y i ≠ 0)) = (1-((2:ℝ)^23)⁻¹)^S.card := by
  let P (v : V) (a : Dye) := v ∈ S → a ≠ 0
  have h (v : V) : avg (fun z => flag (P v z)) =
      if v ∈ S then 1-((2:ℝ)^23)⁻¹ else 1 := by
    by_cases hv : v ∈ S
    · have e (z : Dye) : flag (P v z) = 1 - flag (z = 0) := by
        by_cases l : z = 0 <;> simp [P,l,hv]
      simp_rw [e]
      rw [avg_sub,avg_const,avg_point]
      norm_num [hv,Dye]
    simp [P,hv]
  change avg (fun y : Splash V => flag (∀ v, P v (y v))) = _
  have w (y : Splash V) := flag_all (fun v => P v (y v))
  simp_rw [w]
  rw [avg_pi (fun v z => flag (P v z))]
  simp_rw [h]
  rw [← prod_filter]
  simp


theorem pay_count (p : 2 ≤ k) (u : Full y k U B) (a : A ⊆ B)
    (w : Short k F) (l : ∀ j ∈ A, seen F (fun v => y j v ∧ v ∉ U))
    (e : ¬soft (bitsFor k) F ∅) :
    k*A.card ≤ ((helpful (bitsFor k) F).card+1)*B.card := by
  let H := helpful (bitsFor k) F
  let L i := A.filter fun j => i ∉ U ∧ y j i
  let J := A \ H.biUnion L
  have v (j) (b : j ∈ J) (i) (r : i ∈ H) (o : i ∉ U) (t : y j i) : False := by
    obtain ⟨g,f⟩ := mem_sdiff.mp b
    exact f (mem_biUnion.mpr ⟨i,r,mem_filter.mpr ⟨g,o,t⟩⟩)
  have m := small_core p u (A:=J) (sdiff_subset.trans a) w
    (fun _ b => l _ (mem_sdiff.mp b).1) e v

  have b (i : V) : k*(L i).card ≤ B.card := by
    by_cases z : i ∈ U
    · simp [L,z]
    have d : (L i) ⊆ focus y B {i} := by
      intro j r
      obtain ⟨g,_,t⟩ := mem_filter.mp r
      exact mem_filter.mpr ⟨a g,fun v m => by rw [mem_singleton.mp m];exact t⟩
    have t := u {i} (by simpa using z) (by simp; omega)
    rw [card_singleton,pow_one] at t
    refine (Nat.mul_le_mul (show k ≤ forceRate k by unfold forceRate; omega)
      (card_le_card d)).trans ?_
    exact_mod_cast t
  have sub : A ⊆ J ∪ H.biUnion L := by
    intro j g
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun r => mem_sdiff.mpr ⟨g,r⟩)
  have t := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have d : k*A.card ≤ (H.card+1)*B.card := by
    have f := Nat.mul_le_mul_left k t
    rw [mul_add,Finset.mul_sum] at f
    have s := sum_le_sum (s:=H) (fun i _ => b i)
    rw [sum_const,smul_eq_mul] at s
    rw [add_mul,one_mul]
    omega
  exact d

def tooDear (k : ℕ) (U : Finset V) (F : Family V) (v : Bit V) :=
  seen F v ∧ ¬∃ T : Finset V, T.card ≤ 8 ∧ holds v T ∧ soft (bitsFor k) (strip U F) T

theorem few_dear (p : 2 ≤ k) (u : Full y k U B) (w : Short k F) :
    k^4*(B.filter fun i => tooDear k U F (y i)).card ≤ B.card := by
  let A := B.filter fun i => tooDear k U F (y i)
  change _*A.card ≤ _
  by_cases b : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp b]
  have v (j) (d : j ∈ A) : seen (strip U F) (fun i => y j i ∧ i ∉ U) :=
    strip_up (y:=y) (U:=U) (j:=⟨j,(mem_filter.mp d).1⟩) (mem_filter.mp d).2.1
  obtain ⟨S,s,_,⟨j,h,t⟩,z⟩ := soft_core (by omega) u (filter_subset _ _) b w.strip v
  have e : 8 ≤ S.card := by
    by_contra! a
    exact (mem_filter.mp h).2.2 ⟨S,a.le,t,s⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) e)).trans z

end

/-! ### Surcharge -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V} {D : Finset (Family V)}

def unpaid (k : ℕ) (U : Finset V) (F : Family V) (v : Bit V) (z : Splash V) :=
  seen F v ∧ ¬soft (bitsFor k) (strip U F) ∅ ∧
    ∀ i ∈ helpful (bitsFor k) (strip U F), z i ≠ 0

def invoice (k : ℕ) (U : Finset V) (F : Family V) (v : Bit V) :=
  (k:ℝ)*flag (tooDear k U F v) + prob (unpaid k U F v)

theorem unpaid_cost (p : 2 ≤ k) (u : Full y k U B) (w : Short k F) :
    (k:ℝ)*(∑ i ∈ B, prob (unpaid k U F (y i))) ≤ 2^23*B.card := by
  by_cases e : soft (bitsFor k) (strip U F) ∅
  · simp [prob,unpaid,e]
  let A := B.filter fun j => seen F (y j)
  let H := helpful (bitsFor k) (strip U F)
  let a := (1-((2:ℝ)^23)⁻¹)^H.card
  have z (i) : prob (unpaid k U F (y i)) = a*flag (seen F (y i)) := by
    by_cases h : seen F (y i)
    · simp only [prob,unpaid,h,true_and,e,not_false_eq_true,dye_avoid,flag_yes,mul_one]
      rfl
    simp [prob,unpaid,h]
  simp_rw [z]
  rw [← mul_sum,count_flags,mul_left_comm]
  have t : (k:ℝ)*A.card ≤ ((H.card:ℝ)+1)*B.card := by
    exact_mod_cast pay_count (A:=A) p u (filter_subset _ _) w.strip (fun j d =>
      strip_up (U:=U) (y:=y) (j:=⟨j,(mem_filter.mp d).1⟩) (mem_filter.mp d).2) e
  have na : 0 ≤ a := by unfold a; exact pow_nonneg (by norm_num) _
  refine (mul_le_mul_of_nonneg_left t na).trans ?_
  rw [← mul_assoc,mul_comm a]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (show (H.card:ℝ)+1 ≤ 2^23+H.card by linarith)
    na).trans (dye_avoid_cost _)

theorem invoice_cost (p : 2 ≤ k) (u : Full y k U B) (w : Short k F) :
    (k:ℝ)*(∑ i ∈ B, invoice k U F (y i)) ≤ 2^24*B.card := by
  have t : (k:ℝ)^2 * (B.filter fun i => tooDear k U F (y i)).card ≤ B.card :=
    by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by omega : 0 < k) (by decide : 2 ≤ 4))) (few_dear p u w)
  simp only [invoice,sum_add_distrib,← mul_sum,count_flags]
  linarith only [t,unpaid_cost p u w,Nat.cast_nonneg (α:=ℝ) B.card]

theorem invoice_nn (k : ℕ) (U : Finset V) (F : Family V) (v : Bit V) : 0 ≤ invoice k U F v :=
  add_nonneg (mul_nonneg (by positivity) (flag_nn _)) (avg_nn (fun _ => flag_nn _))

end

/-! ### Full Pay -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V} {D : Finset (Family V)}

def cheapOn (k : ℕ) (U : Finset V) (z : Splash V) (v : Bit V) (F : Family V) :=
  ∃ T : Finset V, T.card ≤ 8 ∧ (unpaid k U F v z ∨ T = ∅) ∧ holds v T ∧
    ∀ a : Wash V, mask 0 z ≤ mask 0 a → holds (mask 0 a) T →
      soft (bitsFor k) (strip U F) (univ.filter (mask 0 a))

theorem soft_lift {S T : Finset V} (h : soft w F S) (u : S ⊆ T) : soft w F T :=
  fun z v => h z (v.sub u)

theorem cheapOn_of {v : Bit V} (z : Splash V) (e : seen F v) (t : ¬tooDear k U F v) :
    cheapOn k U z v F := by
  by_cases u : soft (bitsFor k) (strip U F) ∅
  · exact ⟨∅,by simp,.inr rfl,by simp [holds],fun _ _ _ => soft_lift u (empty_subset _)⟩
  by_cases h : ∀ i ∈ helpful (bitsFor k) (strip U F), z i ≠ 0
  · obtain ⟨T,a,b,d⟩ := not_not.mp (fun g => t ⟨e,g⟩)
    exact ⟨T,a,.inl ⟨e,u,h⟩,b,fun _ _ v => soft_lift d (fun i l =>
      mem_filter.mpr ⟨mem_univ _,v _ l⟩)⟩
  push Not at h
  obtain ⟨i,r,g⟩ := h
  refine ⟨∅,by simp,.inr rfl,by simp [holds],fun a h _ => ?_⟩
  exact soft_lift (mem_filter.mp r).2 (singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_univ _,h i g⟩))

omit [Fintype V] in
theorem almost_all (p : 256 ≤ k) (n : D.card ≤ k^2) :
    (D.card:ℝ)*rho (8*bitsFor k) ≤ rho 12 := by
  have i : 8 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) p
  have h : (D.card:ℝ) ≤ 2^(bitsFor k*2) := by
    rw [pow_mul]
    exact_mod_cast n.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le _)
  refine (mul_le_mul h (rho_antitone (show bitsFor k*2+12 ≤ 8*bitsFor k by
    unfold bitsFor;omega)) (rho_pos _).le (by positivity)).trans_eq ?_
  rw [rho_add,← mul_assoc,rho_cancel,one_mul]

theorem full_pay {v : Bit V} (p : 256 ≤ k) (n : D.card ≤ k^2)
    (l : 2*U.card ≤ k) (t : holds v U) (w : common D v)
    (g : ∀ F ∈ D, ¬tooDear k U F v) (z : Splash V)
    (h : 16*(D.filter fun F => unpaid k U F v z).card ≤ k) :
    suits k D v (mask 0 z) := by
  have q (F) : ∃ T : Finset V, F ∈ D → T.card ≤ 8 ∧ (unpaid k U F v z ∨ T = ∅) ∧
      holds v T ∧ ∀ a : Wash V, mask 0 z ≤ mask 0 a → holds (mask 0 a) T →
      soft (bitsFor k) (strip U F) (univ.filter (mask 0 a)) := by
    by_cases b : F ∈ D
    · obtain ⟨T,t⟩ := cheapOn_of z (w _ b) (g _ b)
      exact ⟨T,fun _ => t⟩
    exact ⟨∅,fun c => (b c).elim⟩
  choose T a using q
  let L := D.filter fun F => unpaid k U F v z
  have s : (L.biUnion T).card ≤ L.card*8 := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun F r => (a F (mem_filter.mp r).1).1
  refine ⟨U ∪ L.biUnion T,(card_union_le _ _).trans (by change 16*L.card ≤ k at h;omega),?_,?_⟩
  · intro i b
    rcases mem_union.mp b with j|j
    · exact t i j
    obtain ⟨F,u,h⟩ := mem_biUnion.mp j
    exact (a F (mem_filter.mp u).1).2.2.1 _ h
  intro d b
  have r (F) (j : F ∈ D) :
      prob (fun y => ¬seen F (dual (twin d y))) ≤ rho (8*bitsFor k) := by
    have c : holds (mask 0 d) (T F) := by
      intro i u
      have q := (a F j).2.1.resolve_right (fun h => by rw [h] at u;contradiction)
      exact b _ (.inl (mem_union_right _ (mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨j,q⟩,u⟩)))
    have m := (a F j).2.2.2 d (fun i g => b i (.inr g)) c d (fun _ e => (mem_filter.mp e).2)
    exact le_trans (avg_mono fun y => flag_mono (mt (strip_down (U:=U) (F:=F)
      (z:=dual (twin d y)) (fun i e => twin_left d y i (b i (.inl (mem_union_left _ e))))))) m
  have e := avg_union D (fun y F => ¬seen F (dual (twin d y)))
  refine le_trans (avg_mono fun y => flag_mono ?_) (e.trans ?_)
  · intro t
    obtain ⟨i,l,b⟩ := not_forall₂.mp t
    exact ⟨i,l,b⟩
  refine (sum_le_sum r).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact almost_all p n

end

/-! ### Suitable -/

section
variable {V Y : Type} [Fintype V] {k w n : ℕ} {F : Family V}
    {B J A : Finset Y} {U S : Finset V} {y : Y → Bit V} {D : Finset (Family V)}

theorem suitable_bill {v : Bit V} (p : 256 ≤ k) (n : D.card ≤ k^2)
    (l : 2*U.card ≤ k) (t : holds v U) (w : common D v)
    (b : (∑ F ∈ D, invoice k U F v)*2^16 ≤ k) :
    suitable k D v := by
  have pk : (0:ℝ) < k := by positivity
  have a (F) (i : F ∈ D) : ¬tooDear k U F v := by
    intro e
    have h := single_le_sum (f:=fun F => invoice k U F v)
      (fun _ _ => invoice_nn _ _ _ _) i
    unfold invoice at h
    rw [flag_yes e,mul_one] at h
    have d : 0 ≤ prob (unpaid k U F v) := avg_nn fun _ => flag_nn _
    unfold invoice at b
    linarith only [h,b,d,pk]
  let P (z : Splash V) := ¬suits k D v (mask 0 z)
  have r (z) : (k:ℝ)*flag (P z) ≤ 16 * ∑ F ∈ D, flag (unpaid k U F v z) := by
    by_cases u : P z
    · rw [flag_yes u,mul_one,count_flags]
      have h : k ≤ 16*(D.filter fun F => unpaid k U F v z).card :=
        le_of_not_ge (fun s => u (full_pay p n l t w a _ s))
      exact_mod_cast h
    rw [flag_no u,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => flag_nn _)
  have d := avg_mono r
  rw [avg_mul,avg_mul,avg_sum] at d
  have e : ∑ F ∈ D, prob (unpaid k U F v) ≤ ∑ F ∈ D, invoice k U F v :=
    sum_le_sum fun F _ => le_add_of_nonneg_left (mul_nonneg (by positivity) (flag_nn _))
  apply le_of_mul_le_mul_left _ pk
  change _*avg (fun z => flag (P z)) ≤ _
  unfold prob at e
  rw [show rho 12 = 1/4096 by norm_num [rho]]
  linarith only [d,e,b]
theorem paid_some (p : 256 ≤ k) (u : Full y k U B) (w : ∀ F ∈ D, Short k F)
    (q : 2^40*D.card ≤ k^2) (a : B.Nonempty) :
    ∃ i ∈ B, (∑ F ∈ D, invoice k U F (y i))*2^16 ≤ k := by
  have pk : (0:ℝ) < k := by positivity
  have c : (2:ℝ)^40*D.card ≤ (k:ℝ)^2 := by exact_mod_cast q
  let f (i : Y) := ∑ F ∈ D, invoice k U F (y i)
  have h : (k:ℝ)*∑ i ∈ B, f i ≤ D.card*(2^24*(B.card:ℝ)) := by
    unfold f
    rw [sum_comm,mul_sum]
    have t := sum_le_sum (s:=D) (fun F d => invoice_cost (by omega : 2 ≤ k) u (w F d))
    rw [sum_const,nsmul_eq_mul] at t
    exact t
  by_contra! j
  have b : ∑ _i ∈ B, (k:ℝ) < ∑ i ∈ B, f i*2^16 :=
    sum_lt_sum_of_nonempty a j
  rw [sum_const,nsmul_eq_mul,← sum_mul] at b
  linarith only [mul_lt_mul_of_pos_left b pk,h,
    mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) B.card)]

end

/-! ### Cohort -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}

include p kp in
omit [Nonempty X] in
theorem Window.cohort (b : plentiful (2*k) B) :
    ∃ U J, J ⊆ B ∧ J.Nonempty ∧ 2*U.card ≤ k ∧ (∀ j ∈ J, holds (y j) U) ∧ Full y k U J := by
  let f (T : Finset V) := (forceRate k)^T.card * (focus y B T).card
  have i : ∅ ∈ band V (4*k) := mem_band.mpr (by simp)
  obtain ⟨S,g,v⟩ := exists_max_image _ f ⟨_,i⟩
  have m := v ∅ i
  have z : focus y B ∅ = B := filter_true_of_mem (by simp [holds])
  change _ ≤ (forceRate k)^S.card * (focus y B S).card at m
  simp only [f,z,card_empty,pow_zero,one_mul] at m
  have j := (show Fintype.card Y ≤ 2^(2*k)*B.card from b).trans (Nat.mul_le_mul_left _ m)
  rw [← mul_assoc] at j
  have l : ∀ a ∈ focus y B S, holds (y a) S := fun _ u => (mem_filter.mp u).2
  have a := p.paid_size j (mem_band.mp g) l
  have h : 0 < (focus y B S).card := Nat.pos_of_ne_zero (by
    intro r; rw [r,mul_zero] at j; exact (Fintype.card_pos (α:=Y)).not_ge j)
  refine ⟨S,_,filter_subset _ _,card_pos.mp h,by omega,l,?_⟩
  intro T e t
  have w := v (S ∪ T) (mem_band.mpr ((card_union_le _ _).trans (by omega)))
  have u : focus y (focus y B S) T ⊆ focus y B (S ∪ T) := by
    intro i q
    obtain ⟨l,h⟩ := mem_filter.mp q
    obtain ⟨b,s⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨b,fun _ d => (mem_union.mp d).elim (s _) (h _)⟩
  have n : 0 < forceRate k := by unfold forceRate; positivity
  unfold f at w
  rw [card_union_of_disjoint e.symm,pow_add,mul_assoc] at w
  exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card u)).trans
    (Nat.le_of_mul_le_mul_left w (pow_pos n _))

include p kp in
omit [Nonempty X] in
theorem Window.payer (b : plentiful (2*k) B)
    (g : ∀ i ∈ B, H i ⊆ D) (h : ∀ i ∈ B, common (H i) (y i))
    (w : ∀ F ∈ D, Short k F) (u : 2^40*D.card ≤ k^2) :
    ∃ i ∈ B, suitable k (H i) (y i) := by
  obtain ⟨S,J,e,n,t,l,r⟩ := p.cohort kp b
  obtain ⟨i,a,z⟩ := paid_some (by omega) r w u n
  have c := g i (e a)
  refine ⟨_,e a,suitable_bill (by omega) ((card_le_card c).trans (by omega))
    t (l _ a) (h _ (e a)) ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg c
    (fun F _ _ => invoice_nn k S F (y i))) (by positivity)) z

end

end MonotoneClique

#print axioms MonotoneClique.dye_avoid_cost
#print axioms MonotoneClique.dye_avoid
#print axioms MonotoneClique.pay_count
#print axioms MonotoneClique.few_dear
#print axioms MonotoneClique.unpaid_cost
#print axioms MonotoneClique.invoice_cost
#print axioms MonotoneClique.invoice_nn
#print axioms MonotoneClique.soft_lift
#print axioms MonotoneClique.cheapOn_of
#print axioms MonotoneClique.almost_all
#print axioms MonotoneClique.full_pay
#print axioms MonotoneClique.suitable_bill
#print axioms MonotoneClique.paid_some
#print axioms MonotoneClique.Window.cohort
#print axioms MonotoneClique.Window.payer
