import Model
import Mathlib.Data.Fintype.Powerset

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Product -/

section
variable {V C D : Type} [Fintype V] [Fintype C] [Fintype D]

theorem avg_pi (f : V → C → ℝ) :
    avg (fun y : V → C => ∏ i, f i (y i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ,
    Fintype.prod_sum]

theorem flag_all (P : V → Prop) : flag (∀ i, P i) = ∏ i, flag (P i) := by
  by_cases h : ∀ i, P i
  · rw [flag_yes h,prod_eq_one (fun i _ => flag_yes (h i))]
  rw [flag_no h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (flag_no hi)).symm

theorem avg_avoid (P : C → Prop) :
    avg (fun y : V → C => flag (∀ i, P (y i))) =
      (avg (fun c => flag (P c))) ^ Fintype.card V := by
  have w (y : V → C) := flag_all (fun i => P (y i))
  simp_rw [w]
  simpa using avg_pi (V:=V) (fun _ c => flag (P c))

variable [Nonempty C]

omit [Nonempty C] in
theorem avg_point (c : C) :
    avg (fun z => flag (z = c)) = (Fintype.card C : ℝ)⁻¹ := by
  simp [avg,flag]

theorem prescribed (S : Finset V) (c : V → C) :
    avg (fun y : V → C => flag (∀ v ∈ S, y v = c v)) = ((Fintype.card C : ℝ)⁻¹)^S.card := by
  let P (v : V) (a : C) := v ∈ S → a = c v
  have h (v : V) :
      avg (fun z => flag (P v z)) = if v ∈ S then (Fintype.card C : ℝ)⁻¹ else 1 := by
    by_cases hv : v ∈ S
    · simpa [P,hv] using avg_point (c v)
    simp [P,hv]
  change avg (fun y : V → C => flag (∀ v, P v (y v))) = _
  have w (y : V → C) := flag_all (fun v => P v (y v))
  simp_rw [w]
  rw [avg_pi (fun v z => flag (P v z))]
  simp_rw [h]
  rw [← prod_filter]
  simp

omit [Nonempty C] in
theorem avg_transpose (f : (C → V → D) → ℝ) :
    avg (fun y : V → C → D => f (fun i v => y v i)) = avg f :=
  avg_iso ⟨fun y i v => y v i,fun y v i => y i v,fun _ => rfl,fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem avg_resample [Nonempty D] [DecidableEq V] (i : V) (f : (V → D) → ℝ) :
    avg (fun y => avg (fun z => f (Function.update y i z))) = avg f := by
  let w : ((V → D) × D) → ((V → D) × D) :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have hw : Function.Involutive w := by
    rintro ⟨p,d⟩
    simp [w]
  have e := avg_iso (Equiv.mk w w hw hw)
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [avg_pair,avg_const] using e

end

/-! ### Replace -/

section
variable {V C D : Type} [Fintype V] [Fintype C] [Fintype D]

variable [Nonempty C] [Nonempty D]

theorem avg_binary (f : Prop → ℝ) (P : C → Prop) :
    avg (fun v => f (P v)) =
    f False + (f True - f False) * avg (fun v => flag (P v)) := by
  have e : (fun v => f (P v)) =
      fun v => f False + (f True - f False) * flag (P v) := by
    funext v; by_cases h : P v <;> simp [h]
  rw [e,avg_add,avg_const,avg_mul]

theorem avg_binary_cmp (f : Prop → ℝ) (hf : Antitone f) (P : C → Prop) (Q : D → Prop)
    (small : avg (fun v => flag (P v)) ≤ avg (fun v => flag (Q v))) :
    avg (fun v => f (Q v)) ≤ avg (fun v => f (P v)) := by
  rw [avg_binary f Q,avg_binary f P]
  exact add_le_add_right
    (mul_le_mul_of_nonpos_left small (sub_nonpos.mpr (hf (show False ≤ True from False.elim)))) _

theorem change_one [DecidableEq V] (F : (V → Prop) → ℝ) (hF : Antitone F)
    (P Q : V → C → Prop) (i : V) (eq : ∀ j, j ≠ i → P j = Q j)
    (small : avg (fun v => flag (P i v)) ≤ avg (fun v => flag (Q i v))) :
    avg (fun y : V → C => F (fun j => Q j (y j))) ≤
      avg (fun y : V → C => F (fun j => P j (y j))) := by
  rw [← avg_resample i (fun y => F (fun j => Q j (y j))),
      ← avg_resample i (fun y => F (fun j => P j (y j)))]
  apply avg_mono
  intro y
  let G (p : Prop) := F (fun j => if j=i then p else P j (y j))
  have anti : Antitone G := by
    intro p q hp; apply hF
    intro j; by_cases e : j = i <;> simp [e,hp]
  have eP (v : C) : (fun j => P j (Function.update y i v j)) =
      (fun j => if j=i then P i v else P j (y j)) := by
    funext j; by_cases e : j = i <;> simp [e]
  have eQ (v : C) : (fun j => Q j (Function.update y i v j)) =
      (fun j => if j=i then Q i v else P j (y j)) := by
    funext j; by_cases e : j = i
    · simp [e]
    simp [e,eq j e]
  simp_rw [eP,eQ]
  exact avg_binary_cmp G anti _ _ small

theorem change_all (F : (V → Prop) → ℝ) (hF : Antitone F)
    (P Q : V → C → Prop)
    (small : ∀ i, avg (fun v => flag (P i v)) ≤ avg (fun v => flag (Q i v))) :
    avg (fun y : V → C => F (fun j => Q j (y j))) ≤
      avg (fun y : V → C => F (fun j => P j (y j))) := by
  let hybrid (S : Finset V) (i : V) := if i ∈ S then Q i else P i
  have step (S : Finset V) : avg (fun y : V → C => F (fun j => hybrid S j (y j))) ≤
      avg (fun y : V → C => F (fun j => P j (y j))) := by
    induction S using Finset.induction_on with
    | empty => simp [hybrid]
    | @insert i S hn ih =>
      refine (change_one F hF (hybrid S) (hybrid (insert i S)) i ?_ ?_).trans ih
      · intro j ne; simp [hybrid,ne]
      · simpa [hybrid,hn] using small i
  simpa [hybrid] using step univ

end

/-! ### Trials -/

section
variable {V C D : Type} [Fintype V] [Fintype C] [Fintype D]

variable [Nonempty C] [Nonempty D]

theorem compare_masks (F : (V → Prop) → ℝ) (hF : Antitone F)
    (P : V → C → Prop) (Q : V → D → Prop)
    (small : ∀ i, avg (fun v => flag (P i v)) ≤ avg (fun v => flag (Q i v))) :
    avg (fun y : V → D => F (fun j => Q j (y j))) ≤
      avg (fun y : V → C => F (fun j => P j (y j))) := by
  let e : (V → C × D) ≃ (V → C) × (V → D) :=
    ⟨fun x => (fun i => (x i).1,fun i => (x i).2),fun y i => (y.1 i,y.2 i),fun _ => rfl,fun _ => rfl⟩
  have l := change_all F hF (fun i v => P i (v : C × D).1) (fun i v => Q i v.2) (by
    intro i; simpa only [avg_pair,avg_const] using small i)
  have e₁ := avg_iso e (fun x => F (fun i => P i (x i).1))
    (fun y => F (fun i => P i (y.1 i))) (fun _ => rfl)
  have e₂ := avg_iso e (fun x => F (fun i => Q i (x i).2))
    (fun y => F (fun i => Q i (y.2 i))) (fun _ => rfl)
  rw [e₁,e₂] at l
  simpa only [avg_pair,avg_const] using l

theorem trial_price {I : Type} [Fintype I] (v : C) (i : I) :
    avg (fun y : I → C => flag (y i = v)) = (Fintype.card C : ℝ)⁻¹ := by
  simpa [avg_point] using prescribed ({i} : Finset (I)) (fun _ => v)

theorem trials {I : Type} [Fintype I] (F : (V → Prop) → Prop)
    (hF : ∀ a b, a ≤ b → F b → F a)
    (v : C) (c : V → D)
    (room : Fintype.card I * Fintype.card D ≤ Fintype.card C) :
    avg (fun y : V → D => flag (F (fun j => y j = c j))) ≤
    avg (fun y : V → C => flag (F (fun j => y j = v))) ^ Fintype.card I := by
  let P (_ : V) (w : I → C) := ∃ i, w i = v
  let Q (i : V) (w : D) := w = c i
  have small (i : V) :
      avg (fun w => flag (P i w)) ≤ avg (fun w => flag (Q i w)) := by
    have b := avg_union univ (fun (w : I → C) i => w i = v)
    simp only [mem_univ,true_and,trial_price,sum_const,card_univ,
      nsmul_eq_mul] at b
    refine b.trans ?_
    change _ ≤ avg (fun w => flag (w = c i))
    rw [avg_point]
    have pc : (0:ℝ) < Fintype.card C := by positivity
    have pd : (0:ℝ) < Fintype.card D := by positivity
    field_simp
    exact_mod_cast room
  refine (compare_masks (fun m => flag (F m))
    (fun a b l => flag_mono (hF a b l)) P Q small).trans ?_
  have le (y : V → I → C) : flag (F (fun j => P j (y j))) ≤
      flag (∀ i, F (fun j => y j i = v)) := by
    exact flag_mono fun e i => hF _ _ (fun _ hit => ⟨i,hit⟩) e
  refine (avg_mono le).trans_eq ?_
  let R (x : V → C) := F (fun j => x j = v)
  exact (avg_transpose (fun z : I → V → C => flag (∀ i, R (z i)))).trans
    (avg_avoid R)

end

/-! ### Overlap -/

section
variable {V I : Type} {A : Finset I} {U : I → Finset V} {m D : ℕ}

theorem power_half {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (small : 2*n*x ≤ 1) :
    (1+x)^n ≤ 2 := by
  have aux (k : ℕ) : (1+x)^k * (1-k*x) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
      nlinarith [show 0 ≤ (k:ℝ) * x^2 by positivity,sq_nonneg x]
  nlinarith [mul_nonneg (show 0 ≤ (1+x)^n by positivity) (sub_nonneg.mpr small),aux n]

def Spread (m : ℕ) (A : Finset I) (U : I → Finset V) :=
  ∀ S, m^S.card * (A.filter fun i => S ⊆ U i).card ≤ A.card

theorem count_flags (A : Finset I) (P : I → Prop) :
    ∑ i ∈ A, flag (P i) = ((A.filter P).card : ℝ) := by
  simp [flag]

theorem Spread.term (h : Spread m A U) (S : Finset V) (mpos : 0 < m) (D : ℕ) :
    ∑ i ∈ A, (D:ℝ)^S.card * flag (S ⊆ U i) ≤
      ((D:ℝ)/m)^S.card * A.card := by
  rw [← mul_sum,count_flags,div_pow,div_mul_eq_mul_div]
  have p : 0 < (m : ℝ)^S.card := by positivity
  rw [le_div_iff₀ p,mul_assoc,mul_comm _ ((m:ℝ)^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_cast
  convert h S using 3
  ext i
  simp

theorem subset_count (S : Finset V) (x : ℝ) :
    (∑ T ∈ S.powerset, x^T.card) = (1+x)^S.card := by
  simpa using (prod_one_add (f:=fun _ => x) S).symm

theorem cost_overlap (S T : Finset V) (D : ℕ) :
    (D:ℝ)^(S ∩ T).card ≤ ∑ W ∈ S.powerset, (D:ℝ)^W.card * flag (W ⊆ T) := by
  have e : S ∩ T ∈ S.powerset := mem_powerset.mpr inter_subset_left
  have h := single_le_sum (f:=fun W : Finset V => (D:ℝ)^W.card * flag (W ⊆ T))
    (fun _ _ => mul_nonneg (by positivity) (flag_nn _)) e
  rwa [flag_yes (show S ∩ T ⊆ T from inter_subset_right),mul_one] at h

theorem Spread.overlap (h : Spread m A U) (mpos : 0 < m) (S : Finset V)
    (small : 2*S.card*D ≤ m) :
    (∑ i ∈ A, (D:ℝ)^(S ∩ U i).card) ≤ 2*A.card := by
  refine (sum_le_sum fun i _ => cost_overlap S (U i) D).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun W _ => h.term W mpos D).trans ?_
  rw [← sum_mul,subset_count]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply power_half (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)),one_mul]
  exact_mod_cast small

end

/-! ### Masks -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}

abbrev Family (V : Type) := Finset (Finset V)

def holds (x : Bit V) (T : Finset V) := ∀ i ∈ T, x i

def accepts (W : I → Finset V) (A : Finset I) (x : Bit V) :=
  ∃ i ∈ A, holds x (W i)

def seen (F : Family V) (x : Bit V) := ∃ T ∈ F, holds x T

def mask (c : C) (y : V → C) : Bit V := fun i => y i = c

def forceOn (c : C) (S : Finset V) (y : V → C) (i : V) :=
  if i ∈ S then c else y i

theorem holds.sub (h : holds x T) (s : S ⊆ T) : holds x S := fun _ t => h _ (s t)

theorem holds.increase (h : holds x T) (e : x ≤ y) : holds y T := fun _ t => e _ (h _ t)

theorem accepts.increase (h : accepts W A x) (e : x ≤ y) : accepts W A y := by
  obtain ⟨i,u,r⟩ := h
  exact ⟨_,u,r.increase e⟩

theorem seen.increase {F : Family V} (h : seen F x) (e : x ≤ y) : seen F y :=
  accepts.increase (W:=id) h e

theorem accepts_image (A : Finset I) (W : I → Finset V) (x : Bit V) :
    accepts W A x ↔ seen (A.image W) x := by
  simp [accepts,seen]

theorem mask_force (c : C) (S : Finset V) (y : V → C) (i : V) :
    mask c (forceOn c S y) i ↔ i ∈ S ∨ mask c y i := by
  by_cases h : i ∈ S <;> simp [mask,forceOn,h]

variable [Fintype C] [Nonempty C] [Fintype V]

theorem avg_update (c : C) (f : (V → C) → ℝ) (h : ∀ y, 0 ≤ f y) (i : V) :
    avg (fun y => f (Function.update y i c)) ≤ Fintype.card C * avg f := by
  rw [← avg_resample i f,← avg_mul]
  apply avg_mono
  intro y
  rw [avg,mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (f:=fun z => f (Function.update y i z)) (fun _ _ => h _) (mem_univ c)

theorem avg_force (c : C) (f : (V → C) → ℝ) (h : ∀ y, 0 ≤ f y) (S : Finset V) :
    avg (fun y => f (forceOn c S y)) ≤ (Fintype.card C:ℝ)^S.card * avg f := by
  induction S using Finset.induction_on with
  | empty => simp [show forceOn c (∅ : Finset V) = id by ext; simp [forceOn]]
  | @insert i S e ih =>
    have t (y : V → C) : forceOn c (insert i S) y = forceOn c S (Function.update y i c) := by
      ext j
      by_cases u : j = i
      · simp [forceOn,u]
      simp [forceOn,u]
    simp_rw [t]
    rw [card_insert_of_notMem e,pow_succ',mul_assoc]
    exact (avg_update c (fun y => f (forceOn c S y)) (fun _ => h _) i).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

end

/-! ### Fragments -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}

def Ready (W : I → Finset V) (A : Finset I) (w R M : ℕ) : Prop :=
  (∀ i ∈ A, (W i).card ≤ w) ∧
  (∀ S : Finset V, R^S.card * (A.filter fun i => S ⊆ W i).card ≤ M) ∧
  (M:ℝ) ≤ A.card + (1/2:ℝ)^(w+1)*M

def saves (W : I → Finset V) (A : Finset I) (w : ℕ) (x : Bit V) (i : I) :=
  ∃ S ⊆ W i, S.card < w ∧ accepts W A (fun v => v ∈ S ∨ x v)

def alone (W : I → Finset V) (A : Finset I) (w : ℕ) (x : Bit V) (i : I) :=
  (W i).card = w ∧ holds x (W i) ∧ ∀ j ∈ A, holds x (W j) → W j = W i

theorem Ready.full (z : Ready W A w R M) {i : I} (e : i ∈ A) (b : ¬saves W A w x i) :
    (W i).card = w :=
  le_antisymm (z.1 i e) (le_of_not_gt fun t =>
    b ⟨_,Subset.rfl,t,i,e,fun _ h => Or.inl h⟩)

theorem Ready.unique (z : Ready W A w R M) {i : I} (e : i ∈ A) (b : ¬saves W A w x i)
    {j : I} (hj : j ∈ A) (h : holds (fun v => v ∈ W i ∨ x v) (W j)) : W j = W i := by
  have r := z.full e b
  have u : w ≤ (W i ∩ W j).card := by
    apply le_of_not_gt
    intro a
    refine b ⟨_,inter_subset_left,a,j,hj,?_⟩
    intro v hv
    exact (h _ hv).imp_left fun t => mem_inter.mpr ⟨t,hv⟩
  have p := eq_of_subset_of_card_le inter_subset_left (r.le.trans u)
  have d : W i ⊆ W j := (subset_iff.mpr fun _ t => inter_subset_right (p.symm ▸ t : _ ∈ W i ∩ W j))
  exact (eq_of_subset_of_card_le d ((z.1 j hj).trans r.ge)).symm

theorem Ready.bad (z : Ready W A w R M) {i : I} (e : i ∈ A)
    (c : C) (y : V → C) (b : ¬saves W A w (mask c y) i) :
    alone W A w (mask c (forceOn c (W i) y)) i := by
  refine ⟨z.full e b,fun v h => (mask_force _ _ _ _).mpr (Or.inl h),?_⟩
  intro j hj u
  exact z.unique e b hj fun v hv => (mask_force _ _ _ _).mp (u _ hv)

theorem Ready.sole (z : Ready W A w R M) (x : Bit V) :
    R^w * (A.filter (alone W A w x)).card ≤ M := by
  by_cases h : ∃ i ∈ A, alone W A w x i
  · obtain ⟨i,_,u⟩ := h
    rw [← u.1]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (z.2.1 (W i))
    intro j hj
    obtain ⟨jA,_,a,_⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨jA,(u.2.2 _ jA a).ge⟩
  have e : A.filter (alone W A w x) = ∅ := by
    exact filter_eq_empty_iff.mpr fun i a b => h ⟨i,a,b⟩
  simp [e]

end

/-! ### Loss Rate -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}
variable [Fintype V] [Fintype C] [Nonempty C]

def wasted (W : I → Finset V) (A : Finset I) (w : ℕ) (x : Bit V) : ℝ :=
  ∑ i ∈ A, flag (¬ saves W A w x i)

def failed (W : I → Finset V) (A : Finset I) (w M : ℕ) (x : Bit V) :=
  (1/2:ℝ)^(w+1)*M < wasted W A w x

omit [Fintype V] in
theorem Ready.single (z : Ready W A w R M) (x : Bit V) :
    (R:ℝ)^w * (∑ i ∈ A, flag (alone W A w x i)) ≤ M := by
  rw [count_flags]
  exact_mod_cast z.sole x

theorem Ready.average (z : Ready W A w R M) (c : C) :
    (R:ℝ)^w * avg (fun y => wasted W A w (mask c y)) ≤
      (Fintype.card C:ℝ)^w * M := by
  let f (y : V → C) (i : I) := flag (alone W A w (mask c y) i)
  have t (i : I) (e : i ∈ A) :
      avg (fun y => flag (¬saves W A w (mask c y) i)) ≤
        (Fintype.card C:ℝ)^w * avg (fun y => f y i) := by
    have l := avg_force c (fun y => f y i) (fun _ => flag_nn _) (W i)
    refine le_trans (avg_mono fun y => flag_mono (z.bad e c y)) (l.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (z.1 i e))
      (avg_nn fun _ => flag_nn _)
  unfold wasted
  rw [avg_sum A (fun y i => flag (¬ saves W A w (mask c y) i))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum t) (by positivity)).trans ?_
  rw [← mul_sum,← avg_sum A f,mul_left_comm,← avg_mul]
  exact mul_le_mul_of_nonneg_left (avg_upper fun _ => z.single _) (by positivity)

theorem Ready.waste (z : Ready W A w R M) (c : C) (e : 32*Fintype.card C ≤ R) :
    avg (fun y => wasted W A w (mask c y)) ≤ (1/32:ℝ)^w*M := by
  have a : (32:ℝ)*Fintype.card C ≤ R := by exact_mod_cast e
  have b := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a w)
    (avg_nn (f:=fun y => wasted W A w (mask c y)) fun _ =>
      sum_nonneg fun _ _ => flag_nn _)).trans (z.average c)
  rw [mul_pow,mul_right_comm] at b
  rw [div_pow,one_pow,one_div,le_inv_mul_iff₀ (by positivity)]
  rwa [mul_comm _ (M:ℝ),mul_le_mul_iff_left₀ (by positivity : 0 < (Fintype.card C:ℝ)^w)] at b

theorem Ready.fail (z : Ready W A w R M) (c : C) (e : 32*Fintype.card C ≤ R)
    (p : 0 < M) (h : 0 < w) : avg (fun y => flag (failed W A w M (mask c y))) ≤ 1/4 := by
  have a : 0 < (1/2:ℝ)^(w+1)*M := by positivity
  apply (mul_le_mul_iff_right₀ a).mp
  rw [← avg_mul]
  refine (avg_mono (g:=fun y => wasted W A w (mask c y)) ?_).trans ((z.waste c e).trans ?_)
  · intro y
    by_cases k : failed W A w M (mask c y)
    · rw [flag_yes k,mul_one]
      exact le_of_lt k
    rw [flag_no k,mul_zero]
    exact sum_nonneg fun _ _ => flag_nn _
  have r : (1/16:ℝ)^w ≤ (1/16:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [show (1/32:ℝ) = 1/2*(1/16) by norm_num,mul_pow,pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (r.trans (by norm_num : (1/16:ℝ)^1 ≤ 1/8))
    (show (0:ℝ) ≤ (1/2:ℝ)^w*M by positivity)]

end

/-! ### Peel -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}

theorem waste_card (A : Finset I) (W : I → Finset V) (w : ℕ) (x : Bit V) :
    ((A.filter (saves W A w x)).card:ℝ) + wasted W A w x = A.card := by
  let P := saves W A w x
  have h (i : I) : flag (P i) + flag (¬P i) = 1 := by
    by_cases y : P i <;> simp [y]
  rw [← count_flags A (saves W A w x)]
  unfold wasted
  rw [← sum_add_distrib]
  change ∑ i ∈ A, (flag (P i) + flag (¬P i)) = _
  simp_rw [h]
  simp

theorem Ready.peel (z : Ready W A (w+1) R M) (h : ¬failed W A (w+1) M x) :
    ∃ (B : Finset I) (U : I → Finset V), Ready U B w R M ∧
      ∀ y, accepts U B y → accepts W A (fun v => x v ∨ y v) := by
  let B := A.filter (saves W A (w+1) x)
  have u (i : I) : ∃ T, i ∈ B → T ⊆ W i ∧ T.card ≤ w ∧
      accepts W A (fun v => v ∈ T ∨ x v) := by
    by_cases t : i ∈ B
    · obtain ⟨T,a,b,c⟩ := (mem_filter.mp t).2
      exact ⟨T,fun _ => ⟨a,Nat.le_of_lt_succ b,c⟩⟩
    exact ⟨∅,fun e => False.elim (t e)⟩
  choose U good using u
  refine ⟨B,U,⟨fun i a => (good i a).2.1,?_,?_⟩,?_⟩
  · intro S
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (z.2.1 S)
    intro i hi
    obtain ⟨iB,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp iB).1,Subset.trans t (good _ iB).1⟩
  · have q := z.2.2
    unfold failed at h
    obtain e := waste_card A W (w+1) x
    unfold B
    rw [pow_succ _ (w+1)] at q h
    linarith
  rintro y ⟨i,e,v⟩
  apply (good _ e).2.2.increase
  exact fun _ => Or.rec (fun t => Or.inr (v _ t)) Or.inl

theorem Ready.zero (z : Ready W A 0 R M) (p : 0 < M) (x : Bit V) : accepts W A x := by
  have a : 0 < A.card := by
    have e := z.2.2
    have b : 0 < (M:ℝ) := by positivity
    have i : 0 < (A.card:ℝ) := by linarith
    exact_mod_cast i
  obtain ⟨i,hi⟩ := card_pos.mp a
  exact ⟨_,hi,by simp [holds,card_eq_zero.mp (Nat.eq_zero_of_le_zero (z.1 _ hi))]⟩

end

/-! ### Repeat Mask -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}
variable [Fintype V] [Fintype C] [Nonempty C]

def combined (c : C) {n : ℕ} (y : Fin n → V → C) : Bit V :=
  fun v => ∃ i, y i v = c

def residual (W : I → Finset V) (A : Finset I) (c : C) (n : ℕ) (x : Bit V) :=
  avg (fun y : Fin n → V → C => flag (¬accepts W A (fun v => x v ∨ combined c y v)))

def missed (W : I → Finset V) (A : Finset I) (c : C) (n : ℕ) :=
  avg (fun y : Fin n → V → C => flag (¬accepts W A (combined c y)))

omit [Nonempty C] in
theorem renewal (W : I → Finset V) (A : Finset I) (c : C) (n : ℕ) :
    missed W A c (n+1) = avg (fun y => residual W A c n (mask c y)) := by
  let e : ((V → C) × (Fin n → V → C)) ≃ (Fin (n+1) → V → C) :=
    Fin.consEquiv (fun _ => V → C)
  have j (p : (V → C) × (Fin n → V → C)) :
      combined c (e p) = fun i => mask c p.1 i ∨ combined c p.2 i := by
    ext i
    unfold combined mask
    rw [Fin.exists_fin_succ]
    simp [e]
  have h := avg_iso e
    (fun p => flag (¬accepts W A (fun i => mask c p.1 i ∨ combined c p.2 i)))
    (fun y => flag (¬accepts W A (combined c y))) (fun p => by rw [j])
  rw [avg_pair] at h
  exact h.symm

omit [Nonempty C] in
theorem residual_le (W : I → Finset V) (A : Finset I) (c : C) (n : ℕ) (x : Bit V) :
    residual W A c n x ≤ missed W A c n :=
  avg_mono fun _ => flag_mono fun e v => e (v.increase fun _ => Or.inr)

def leftOver (w n : ℕ) := (4:ℝ)^w * (1/2:ℝ)^n

theorem Ready.repeat (z : Ready W A w R M) (c : C) (e : 32*Fintype.card C ≤ R)
    (p : 0 < M) (n : ℕ) : missed W A c n ≤ leftOver w n := by
  induction n generalizing W A w with
  | zero =>
    unfold leftOver
    rw [pow_zero,mul_one]
    exact (avg_upper fun _ => flag_le _).trans (one_le_pow₀ (by norm_num))
  | succ n ih =>
    cases w with
    | zero =>
      have h : missed W A c (n+1) = 0 := by simp [missed,z.zero p]
      rw [h]
      unfold leftOver
      positivity
    | succ w =>
      rw [renewal]
      have b : 0 ≤ leftOver (w+1) n := by unfold leftOver; positivity
      have a : 0 ≤ leftOver w n := by unfold leftOver; positivity
      have l (y : V → C) : residual W A c n (mask c y) ≤
          leftOver w n + leftOver (w+1) n * flag (failed W A (w+1) M (mask c y)) := by
        by_cases h : failed W A (w+1) M (mask c y)
        · rw [flag_yes h,mul_one]
          exact (residual_le _ _ _ _ _).trans ((ih z).trans (le_add_of_nonneg_left a))
        rw [flag_no h,mul_zero,add_zero]
        obtain ⟨B,U,u,t⟩ := z.peel h
        exact le_trans (avg_mono fun _ => flag_mono (mt (t _))) (ih u)
      refine (avg_mono l).trans ?_
      rw [avg_add,avg_const,avg_mul]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (z.fail c e p (by omega)) b)).trans_eq ?_
      unfold leftOver
      ring

end

/-! ### Hit -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M : ℕ}
variable [Fintype V] [Fintype C] [Nonempty C]

theorem mask_rate {D : Type} [Fintype D] [Nonempty D] (c : C) (v : D) (n : ℕ)
    (room : n * Fintype.card D ≤ Fintype.card C) :
    avg (fun y => flag (¬accepts W A (mask v y))) ≤ missed W A c n := by
  let P (_ : V) (w : Fin n → C) := ∃ i, w i = c
  let Q (_ : V) (w : D) := w = v
  have small (i : V) :
      avg (fun w => flag (P i w)) ≤ avg (fun w => flag (Q i w)) := by
    have b := avg_union univ (fun (w : Fin n → C) i => w i = c)
    have one (i : Fin n) : avg (fun w : Fin n → C => flag (w i = c)) = (Fintype.card C:ℝ)⁻¹ := by
      convert trial_price c i using 3
    simp only [mem_univ,true_and,one,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at b
    refine b.trans ?_
    change _ ≤ avg (fun w => flag (w = v))
    rw [avg_point]
    have pc : (0:ℝ) < Fintype.card C := by positivity
    have pd : (0:ℝ) < Fintype.card D := by positivity
    field_simp
    exact_mod_cast room
  refine (compare_masks (fun m => flag (¬accepts W A m))
    (fun _ _ l => flag_mono (mt fun e => e.increase l)) P Q small).trans_eq ?_
  exact avg_iso ⟨fun y i v => y v i,fun y v i => y i v,fun _ => rfl,fun _ => rfl⟩
    _ (fun z : Fin n → V → C => flag (¬accepts W A (combined c z))) (fun _ => rfl)

abbrev Hue := Fin (2^20)
def rho (n : ℕ) := (1/2:ℝ)^n

theorem rho_antitone : Antitone rho :=
  fun _ _ l => pow_le_pow_of_le_one (by norm_num) (by norm_num) l

theorem rho_add (m n : ℕ) : rho (m+n) = rho m * rho n := pow_add _ _ _

theorem rho_pos (n : ℕ) : 0 < rho n := by unfold rho; positivity

theorem rho_cancel (n : ℕ) : (2:ℝ)^n * rho n = 1 := by
  rw [rho,← mul_pow]
  norm_num

theorem spread_hit (z : Spread R A W) (n : A.Nonempty) (l : ∀ i ∈ A, (W i).card ≤ w)
    (p : 0 < w) (r : 2^35*w ≤ R) :
    avg (fun y => flag (¬accepts W A (mask (0 : Hue) y))) ≤ rho (648*w) := by
  let D := Fin (2^30*w)
  have : Nonempty D := Fin.pos_iff_nonempty.mp (by positivity)
  have y : Ready W A w R A.card := ⟨l,z,le_add_of_nonneg_right (by positivity)⟩
  have m : 650*w * Fintype.card Hue ≤ Fintype.card D := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  have b : 32 * Fintype.card D ≤ R := by
    rw [Fintype.card_fin]
    omega
  let c := Classical.arbitrary D
  refine (mask_rate c _ _ m).trans ((y.repeat c b (card_pos.mpr n) (650*w)).trans_eq ?_)
  rw [leftOver,show 650*w = 2*w+648*w by omega,pow_add,← mul_assoc,← rho]
  rw [show (4:ℝ)^w = 2^(2*w) by rw [pow_mul]; norm_num,rho_cancel,one_mul]
  rfl

end

end MonotoneClique

#print axioms MonotoneClique.avg_pi
#print axioms MonotoneClique.flag_all
#print axioms MonotoneClique.avg_avoid
#print axioms MonotoneClique.avg_point
#print axioms MonotoneClique.prescribed
#print axioms MonotoneClique.avg_transpose
#print axioms MonotoneClique.avg_resample
#print axioms MonotoneClique.avg_binary
#print axioms MonotoneClique.avg_binary_cmp
#print axioms MonotoneClique.change_one
#print axioms MonotoneClique.change_all
#print axioms MonotoneClique.compare_masks
#print axioms MonotoneClique.trial_price
#print axioms MonotoneClique.trials
#print axioms MonotoneClique.power_half
#print axioms MonotoneClique.count_flags
#print axioms MonotoneClique.Spread.term
#print axioms MonotoneClique.subset_count
#print axioms MonotoneClique.cost_overlap
#print axioms MonotoneClique.Spread.overlap
#print axioms MonotoneClique.holds.sub
#print axioms MonotoneClique.holds.increase
#print axioms MonotoneClique.accepts.increase
#print axioms MonotoneClique.seen.increase
#print axioms MonotoneClique.accepts_image
#print axioms MonotoneClique.mask_force
#print axioms MonotoneClique.avg_update
#print axioms MonotoneClique.avg_force
#print axioms MonotoneClique.Ready.full
#print axioms MonotoneClique.Ready.unique
#print axioms MonotoneClique.Ready.bad
#print axioms MonotoneClique.Ready.sole
#print axioms MonotoneClique.Ready.single
#print axioms MonotoneClique.Ready.average
#print axioms MonotoneClique.Ready.waste
#print axioms MonotoneClique.Ready.fail
#print axioms MonotoneClique.waste_card
#print axioms MonotoneClique.Ready.peel
#print axioms MonotoneClique.Ready.zero
#print axioms MonotoneClique.renewal
#print axioms MonotoneClique.residual_le
#print axioms MonotoneClique.Ready.repeat
#print axioms MonotoneClique.mask_rate
#print axioms MonotoneClique.rho_antitone
#print axioms MonotoneClique.rho_add
#print axioms MonotoneClique.rho_pos
#print axioms MonotoneClique.rho_cancel
#print axioms MonotoneClique.spread_hit
