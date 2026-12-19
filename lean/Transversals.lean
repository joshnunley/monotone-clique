import Compression

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Hash -/

section
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [Nonempty B] [Nonempty D] {H : D → A → B}

def Universal (H : D → A → B) :=
  ∀ a b, a ≠ b → prob (fun d => H d a = H d b) ≤ (Fintype.card B : ℝ)⁻¹

def marked (H : D → A → B) (a : A) (s : D × B) := flag (H s.1 a = s.2)

omit [Fintype A] [Nonempty B] in
theorem marked_one (H : D → A → B) (a : A) :
    avg (marked H a) = (Fintype.card B : ℝ)⁻¹ := by
  rw [avg_pair]
  have w (d : D) : avg (fun c => marked H a (d,c)) = (Fintype.card B : ℝ)⁻¹ := by
    simpa only [marked,eq_comm] using avg_point (H d a)
  simp only [w,avg_const]

omit [Fintype A] [Nonempty B] [Nonempty D] in
theorem Universal.two (u : Universal H) {a b : A} (h : a ≠ b) :
    avg (fun s => marked H a s * marked H b s) ≤ (Fintype.card B : ℝ)⁻¹ ^ 2 := by
  have w (d : D) (c : B) :
      marked H a (d,c) * marked H b (d,c) = flag (H d a = H d b)*flag (c = H d a) := by
    simp only [marked,← flag_and]
    congr 1
    exact propext ⟨fun t => ⟨t.1.trans t.2.symm,t.1.symm⟩,
      fun t => ⟨t.2.symm,t.1.symm.trans t.2.symm⟩⟩
  rw [avg_pair]
  simp only [w,avg_mul,avg_point,avg_right,sq]
  exact mul_le_mul_of_nonneg_right (u a b h) (by positivity)

def deviation (H : D → A → B) (a : A) (s : D × B) :=
  marked H a s - (Fintype.card B : ℝ)⁻¹

omit [Fintype A] in
theorem Universal.variance (u : Universal H) (a b : A) :
    avg (fun s => deviation H a s * deviation H b s) ≤
      if a = b then (Fintype.card B : ℝ)⁻¹ else 0 := by
  simp only [deviation,sub_mul,mul_sub,avg_sub,avg_const,avg_mul,avg_right,marked_one]
  by_cases hab : a = b
  · subst b
    have w (s : D × B) : marked H a s * marked H a s = marked H a s := by
      unfold marked flag
      split <;> simp
    simp only [w,marked_one,if_true]
    nlinarith [sq_nonneg (Fintype.card B : ℝ)⁻¹]
  rw [if_neg hab]
  nlinarith [u.two hab]

def loadCount (H : D → A → B) (T : Finset A) (s : D × B) := ∑ a ∈ T, marked H a s

def targetCount (B : Type) [Fintype B] (T : Finset A) :=
  (T.card : ℝ) * (Fintype.card B : ℝ)⁻¹

omit [Fintype A] in
theorem Universal.total (u : Universal H) (T : Finset A) :
    avg (fun s => (loadCount H T s - targetCount B T)^2) ≤ targetCount B T := by
  have w (s : D × B) : (loadCount H T s - targetCount B T)^2 =
      ∑ a ∈ T, ∑ b ∈ T, deviation H a s * deviation H b s := by
    simp [loadCount,targetCount,sq,← mul_sum,← sum_mul,deviation,sum_sub_distrib]
  simp_rw [w]
  rw [avg_sum T (fun s a => ∑ b ∈ T, deviation H a s * deviation H b s)]
  have r (a : A) (ha : a ∈ T) :
      avg (fun s => ∑ b ∈ T, deviation H a s * deviation H b s) ≤
        (Fintype.card B : ℝ)⁻¹ := by
    rw [avg_sum T (fun s b => deviation H a s * deviation H b s)]
    refine (sum_le_sum fun b _ => u.variance a b).trans ?_
    simp [ha]
  simpa [targetCount] using sum_le_sum r

end

/-! ### Band Size -/

section
variable {V : Type} {l : ℕ}

theorem encode_small (S : Finset V) (h : S.card ≤ l) :
    ∃ a : Fin l → Option V, ∀ v, v ∈ S ↔ ∃ j, a j = some v := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=↥S) (β:=Fin l) (by simpa using h)
  let a := Function.extend e (fun v => some v.val) (fun _ => none)
  refine ⟨a,fun v => ⟨fun hv => ⟨e ⟨v,hv⟩,e.injective.extend_apply _ _ _⟩,?_⟩⟩
  rintro ⟨j,hj⟩
  by_cases t : ∃ w, e w = j
  · obtain ⟨w,rfl⟩ := t
    have g : some w.val = some v := (e.injective.extend_apply _ _ _).symm.trans hj
    rw [← Option.some.inj g]
    exact w.property
  simp [a,t] at hj

variable (V : Type) [Fintype V]

theorem band_card (l : ℕ) : (band V l).card ≤ (Fintype.card V + 1)^l := by
  let f (a : Fin l → Option V) := univ.filter fun v => ∃ j, a j = some v
  have e : (band V l).card ≤ (univ : Finset (Fin l → Option V)).card := by
    apply card_le_card_of_surjOn f
    intro S h
    obtain ⟨a,ha⟩ := encode_small S (mem_band.mp h)
    refine ⟨a,mem_univ _,?_⟩
    ext v
    simp [f,ha v]
  simpa [Fintype.card_fun] using e

end

/-! ### Concentrate -/

section
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [Nonempty B] [Nonempty D] {H : D → A → B}

def wild (H : D → A → B) (T : Finset A) (p : ℝ) (s : D × B) :=
  p/2 < |loadCount H T s - targetCount B T|

omit [Fintype A] in
theorem Universal.tail (u : Universal H) (T : Finset A) {p : ℝ}
    (lo : 0 < p) (hi : targetCount B T ≤ p) :
    p * prob (wild H T p) ≤ 4 := by
  have h (s : D × B) :
      p * p * flag (wild H T p s) ≤ 4 * (loadCount H T s - targetCount B T)^2 := by
    by_cases bad : wild H T p s
    · rw [flag_yes bad]
      unfold wild at bad
      nlinarith [sq_abs (loadCount H T s - targetCount B T)]
    rw [flag_no bad,mul_zero]
    positivity
  have h' := avg_mono h
  rw [avg_mul,avg_mul,mul_assoc] at h'
  apply le_of_mul_le_mul_left _ lo
  exact h'.trans ((mul_le_mul_of_nonneg_left ((u.total T).trans hi)
    (show (0:ℝ) ≤ 4 by norm_num)).trans_eq (mul_comm _ _))

theorem possible {X : Type} [Fintype X] [Nonempty X] {P Q : X → Prop}
    (p : prob P ≤ 1/4) (q : prob Q ≤ 1/4) : ∃ x, ¬P x ∧ ¬Q x := by
  by_contra! h
  have fail : 1 ≤ prob P + prob Q := by
    unfold prob
    rw [← avg_add]
    apply avg_lower
    intro x
    have t : P x ∨ Q x := or_iff_not_imp_left.mpr (h x)
    exact (flag_yes t).symm.le.trans (flag_or _ _)
  linarith

theorem prob_options {X V : Type} [Fintype X] [Fintype V] {l : ℕ}
    {p : Finset V → X → Prop} {c : ℝ}
    (h : ∀ S : Finset V, S.card ≤ l → c * prob (p S) ≤ 4)
    (b : 16 * ((Fintype.card V:ℝ) + 1)^l ≤ c) :
    prob (fun x => ∃ S ∈ band V l, p S x) ≤ 1/4 := by
  have hc : 0 < c := lt_of_lt_of_le (by positivity) b
  apply le_of_mul_le_mul_left _ hc
  refine (mul_le_mul_of_nonneg_left (avg_union (band V l) (fun x S => p S x)) hc.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun S hs => h S (mem_band.mp hs)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have g : ((band V l).card:ℝ) ≤ ((Fintype.card V:ℝ) + 1)^l := by exact_mod_cast band_card V l
  linarith

end

/-! ### Choices -/

section
variable {I J B D : Type} [Fintype I] [Fintype J] [Nonempty J]
  [Fintype B] [Fintype D] [Nonempty B] [Nonempty D] {H : D → (I → J) → B}
  {l R : ℕ} {s : D × B}

def chosenFlags (y : I → J) : Bit (I × J) := fun p => y p.1 = p.2

def extensions (S : Finset (I × J)) := (univ : Finset (I → J)).filter fun y =>
  holds (chosenFlags y) S

omit [Nonempty J] in
@[simp] theorem ext_empty : extensions (∅ : Finset (I × J)) = univ := by
  simp [extensions,holds]

theorem count_extensions (S : Finset (I × J)) :
    ((extensions S).card : ℝ) ≤
      Fintype.card (I → J) * ((Fintype.card J : ℝ)⁻¹)^S.card := by
  by_cases n : (extensions S).Nonempty
  · obtain ⟨a,ha⟩ := n
    have h := (mem_filter.mp ha).2
    have he : (S.image Prod.fst).card = S.card := by
      apply card_image_of_injOn
      intro v hv w hw e
      exact Prod.ext e (by rw [← h v hv,← h w hw,e])
    have p : avg (fun y => flag (holds (chosenFlags y) S)) ≤
        avg (fun y : I → J => flag (∀ i ∈ S.image Prod.fst, y i = a i)) := by
      apply avg_mono
      intro y
      refine flag_mono fun hy i hi => ?_
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact (hy v hv).trans (h v hv).symm
    rw [prescribed,he,avg,count_flags,div_le_iff₀ (by positivity),mul_comm] at p
    exact p
  rw [not_nonempty_iff_eq_empty.mp n,card_empty,Nat.cast_zero]
  positivity

def ceilingLoad (I J B : Type) [Fintype I] [Fintype J] [Fintype B] (l : ℕ) :=
  targetCount B (univ : Finset (I → J)) * ((Fintype.card J : ℝ)⁻¹)^l

theorem ceils (S : Finset (I × J)) :
    targetCount B (extensions S) ≤ ceilingLoad I J B S.card := by
  unfold ceilingLoad targetCount
  rw [card_univ,mul_right_comm (Fintype.card (I → J):ℝ)]
  exact mul_le_mul_of_nonneg_right (count_extensions _) (by positivity)

theorem ceiling_pos : 0 < ceilingLoad I J B l := by
  unfold ceilingLoad targetCount
  rw [card_univ]
  positivity

theorem ceiling_step {m : ℕ} (e : m ≤ l) : ceilingLoad I J B l ≤ ceilingLoad I J B m := by
  unfold ceilingLoad targetCount
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ?_ e)
    (by positivity)
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α:=J))

def overload (H : D → (I → J) → B) (l : ℕ) (s : D × B) :=
  ∃ S ∈ band (I × J) l, wild H (extensions S) (ceilingLoad I J B S.card) s

theorem Universal.light (h : Universal H)
    (b : 16*((Fintype.card (I × J):ℝ) + 1)^l ≤ ceilingLoad I J B l) :
    prob (overload H l) ≤ 1/4 := by
  apply prob_options _ b
  intro S u
  exact (mul_le_mul_of_nonneg_right (ceiling_step u) (avg_nn (fun _ => flag_nn _))).trans
    (h.tail _ ceiling_pos (ceils S))

end

/-! ### Buckets -/

section
variable {I J B D : Type} [Fintype I] [Fintype J]
  [Fintype B] {H : D → (I → J) → B}
  {l R : ℕ} {s : D × B}

abbrev Bucket (H : D → (I → J) → B) (s : D × B) := {y // H s.1 y = s.2}

def positiveInput (H : D → (I → J) → B) (s : D × B) (y : Bucket H s) := chosenFlags y.val

omit [Fintype B] in
theorem load_all (H : D → (I → J) → B) (s : D × B) :
    loadCount H univ s = (Fintype.card (Bucket H s):ℝ) := by
  simp only [loadCount,marked,count_flags,Bucket,Fintype.card_subtype]

omit [Fintype B] in
theorem load_flags (H : D → (I → J) → B) (s : D × B) (S : Finset (I × J)) :
    loadCount H (extensions S) s =
      ∑ v : Bucket H s, flag (holds (positiveInput H s v) S) := by
  let f (y : I → J) := flag (holds (chosenFlags y) S)
  have h (y : I → J) : y ∈ (univ.filter fun z => H s.1 z = s.2) ↔ H s.1 y = s.2 := by simp
  refine Eq.trans ?_ (sum_subtype _ h f)
  simp only [loadCount,extensions,marked,f,count_flags,filter_filter,and_comm]

variable [Nonempty J] [Nonempty B]

omit [Nonempty J] [Nonempty B] in
theorem load_min (h : ¬overload H l s) :
    targetCount B (univ : Finset (I → J))/2 ≤ loadCount H univ s := by
  have w := not_lt.mp (show ¬wild H (extensions ∅) (ceilingLoad I J B (∅ : Finset (I × J)).card) s
    from fun e => h ⟨∅,mem_band.mpr (by simp),e⟩)
  simp only [ext_empty,ceilingLoad,card_empty,pow_zero,mul_one] at w
  linarith [(abs_le.mp w).1]

theorem has_bucket (h : ¬overload H l s) : Nonempty (Bucket H s) := by
  have w := load_min h
  rw [load_all] at w
  have p : 0 < targetCount B (univ : Finset (I → J)) := by
    unfold targetCount
    rw [card_univ]
    positivity
  exact Fintype.card_pos_iff.mp (by exact_mod_cast (lt_of_lt_of_le (half_pos p) w))

theorem load_max (h : ¬overload H l s) (S : Finset (I × J)) (u : S.card ≤ l) :
    loadCount H (extensions S) s ≤ 3 * loadCount H univ s * ((Fintype.card J:ℝ)⁻¹)^S.card := by
  have w := not_lt.mp (show ¬wild H (extensions S) (ceilingLoad I J B S.card) s
    from fun e => h ⟨S,mem_band.mpr u,e⟩)
  have c := ceils (B:=B) S
  have a := (abs_le.mp w).2
  unfold ceilingLoad at a c
  linarith [mul_le_mul_of_nonneg_right (load_min h)
    (show 0 ≤ ((Fintype.card J:ℝ)⁻¹)^S.card by positivity)]

theorem sparse_bucket (h : ¬overload H l s) (b : R * 2^24 ≤ Fintype.card J) :
    Sparse R l (positiveInput H s) := by
  intro S u
  have := has_bucket h
  have p : 0 < (Fintype.card (Bucket H s):ℝ) := by positivity
  rw [avg,← load_flags,← mul_div_assoc,div_le_iff₀ p,← load_all]
  refine (mul_le_mul_of_nonneg_left (load_max h S u) (by positivity : 0 ≤ (R:ℝ)^S.card)).trans ?_
  have m : (R:ℝ)* (Fintype.card J:ℝ)⁻¹ ≤ (1/2)^24 := by
    rw [← div_eq_mul_inv,one_div,inv_pow,div_le_iff₀ (by positivity),
        inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast b
  have r : ((R:ℝ)*(Fintype.card J:ℝ)⁻¹)^S.card ≤ rho (24*S.card) := by
    rw [rho,pow_mul]
    exact pow_le_pow_left₀ (by positivity) m _
  rw [load_all]
  rw [mul_pow] at r
  linarith only [mul_le_mul_of_nonneg_right r p.le]

end

/-! ### Parity -/

section
variable {X B V : Type} [Fintype X] [AddCommGroup B] {l : ℕ}

structure Parity (B X : Type) [AddCommGroup B] [Fintype X] where
  val : B → X → ℝ
  sign : ∀ b x, val b x = 1 ∨ val b x = -1
  add : ∀ a b x, val (a+b) x = val a x * val b x
  fair : ∀ a, a ≠ 0 → avg (val a) = 0

variable (p : Parity B X)

theorem Parity.sq (b : B) (x : X) : p.val b x * p.val b x = 1 := by
  rcases p.sign b x with h|h <;> rw [h] <;> norm_num

theorem Parity.zero (x : X) : p.val 0 x = 1 := by
  simpa [p.sq] using p.add 0 0 x

theorem Parity.sub (a b : B) (x : X) : p.val (a-b) x = p.val a x * p.val b x := by
  calc
    _ = p.val (a-b) x * (p.val b x * p.val b x) := by rw [p.sq,mul_one]
    _ = _ := by rw [← mul_assoc,← p.add,sub_add_cancel]

theorem Parity.sum (S : Finset V) (g : V → B) (x : X) :
    p.val (∑ v ∈ S, g v) x = ∏ v ∈ S, p.val (g v) x := by
  induction S using Finset.induction_on with
  | empty => simp [p.zero]
  | @insert v S h ih => rw [sum_insert h,p.add,prod_insert h,ih]

abbrev Rejecting (b : B) := {x // p.val b x = -1}

theorem Parity.rejects [Nonempty X] {b : B} (h : b ≠ 0) : Nonempty (Rejecting p b) := by
  by_contra e
  have q (x : X) : p.val b x = 1 := (p.sign b x).resolve_right fun t => e ⟨⟨x,t⟩⟩
  have u := p.fair b h
  rw [funext q,avg_const] at u
  norm_num at u

theorem Parity.restricted {b u : B} (h : u ≠ 0) (t : u ≠ b) :
    avg (fun x : Rejecting p b => p.val u x.val) = 0 := by
  let S := univ.filter fun x => p.val b x = -1
  have hz : avg (fun x => p.val u x - p.val (u-b) x) = 0 := by
    rw [avg_sub,p.fair u h,p.fair _ (sub_ne_zero.mpr t),sub_zero]
  have a (x : X) : p.val u x - p.val (u-b) x =
      2 * (if p.val b x = -1 then p.val u x else 0) := by
    rw [p.sub]
    rcases p.sign b x with z|z <;> rw [z] <;> norm_num
    ring
  by_cases n : Nonempty X
  · have q : (∑ x ∈ S, p.val u x) = 0 := by
      simp_rw [a] at hz
      rw [avg,← mul_sum,← sum_filter,div_eq_zero_iff] at hz
      exact (mul_eq_zero.mp (hz.resolve_right (by positivity))).resolve_left (by norm_num)
    rw [sum_subtype S (p:=fun x => p.val b x = -1) (by simp [S]) (p.val u)] at q
    rw [avg,q,zero_div]
  have : IsEmpty (Rejecting p b) := ⟨fun x => n ⟨x.val⟩⟩
  simp [avg]

end

/-! ### Syndrome -/

section
variable {X B V : Type} [Fintype X] [AddCommGroup B] {l : ℕ}

def codeSum (A : V → B) (S : Finset V) := ∑ i ∈ S, A i

def fault (A : V → B) (b : B) (S T : Finset V) :=
  (S ≠ T ∧ codeSum A S = codeSum A T) ∨ codeSum A S - codeSum A T = b

def conflict [Fintype V] (A : V → B) (b : B) (l : ℕ) :=
  ∃ e ∈ band V l ×ˢ band V l, fault A b e.1 e.2

variable (p : Parity B X) (A : V → B) (b : B)

def negativeInput (v : Rejecting p b) : Bit V := fun i => p.val (A i) v.val = 1

theorem Parity.obstruction {I : Type} [Fintype I] (v : Rejecting p b) (e : I → V)
    (h : (∑ i, A (e i)) = b) : ¬∀ i, negativeInput p A b v (e i) := by
  intro t
  have z := p.sum univ (fun i => A (e i)) v.val
  rw [h,v.property,prod_eq_one (fun i _ => t i)] at z
  norm_num at z

theorem Parity.test_sign (S : Finset V) (v : Rejecting p b) :
    signs (negativeInput p A b) S v = p.val (codeSum A S) v.val := by
  rw [codeSum,p.sum,signs]
  apply prod_congr rfl
  intro i _
  rcases p.sign (A i) v.val with h|h <;> norm_num [signBit,negativeInput,h]

variable [Fintype V] {A b}

theorem target_ne (h : ¬conflict A b l) : b ≠ 0 :=
  fun e => h ⟨(∅,∅),mem_product.mpr ⟨mem_band.mpr (by simp),mem_band.mpr (by simp)⟩,
    .inr (by simp [e])⟩

theorem Parity.orth (h : ¬conflict A b l) [Nonempty X] :
    Orthogonal (band V l) (signs (negativeInput p A b)) := by
  have := p.rejects (target_ne h)
  constructor
  · intro S _
    exact avg_upper fun v => by rw [p.test_sign,p.sq]
  intro S s T t g
  have a : ¬fault A b S T := fun e => h ⟨(S,T),mem_product.mpr ⟨s,t⟩,e⟩
  have d : codeSum A S ≠ codeSum A T := fun r => a (.inl ⟨g,r⟩)
  have u : codeSum A S - codeSum A T ≠ b := fun r => a (.inr r)
  simp only [dot,p.test_sign,← p.sub]
  exact p.restricted (sub_ne_zero.mpr d) u

end

/-! ### Faults -/

section
variable {V D B : Type} [Fintype V] [Fintype D] [Nonempty D]
    [AddCommGroup B] [Fintype B] {A : D → V → B} {l : ℕ}

def AlmostFree (A : D → V → B) (l : ℕ) :=
  ∀ S T : Finset V, S.card ≤ l → T.card ≤ l → S ≠ T →
    prob (fun d => codeSum (A d) S = codeSum (A d) T) ≤ (Fintype.card B:ℝ)⁻¹

omit [Fintype V] in
theorem AlmostFree.fault (a : AlmostFree A l) {S T : Finset V}
    (u : S.card ≤ l) (v : T.card ≤ l) :
    prob (fun s : D × B => MonotoneClique.fault (A s.1) s.2 S T) ≤ 2 * (Fintype.card B:ℝ)⁻¹ := by
  let P d := S ≠ T ∧ codeSum (A d) S = codeSum (A d) T
  let z d := codeSum (A d) S - codeSum (A d) T
  have h : prob P ≤ (Fintype.card B:ℝ)⁻¹ := by
    by_cases e : S = T
    · simp only [P,e,ne_eq,not_true_eq_false,false_and,prob,not_false_eq_true,flag_no,avg_const]
      positivity
    exact (avg_mono fun _ => flag_mono fun p => p.2).trans (a S T u v e)
  have m (d : D) : avg (fun b => flag (z d = b)) = (Fintype.card B:ℝ)⁻¹ := by
    simpa only [eq_comm] using avg_point (z d)
  have f (d : D) : avg (fun b => flag (MonotoneClique.fault (A d) b S T)) ≤
      flag (P d) + (Fintype.card B:ℝ)⁻¹ := by
    refine (avg_mono (fun b => flag_or (P d) (z d = b))).trans ?_
    rw [avg_add,avg_const,m]
  rw [prob,avg_pair]
  refine (avg_mono f).trans ?_
  rw [avg_add,avg_const,two_mul]
  exact add_le_add_left h _

theorem AlmostFree.clean (a : AlmostFree A l)
    (b : 8*((Fintype.card V:ℝ)+1)^(l+l) ≤ (Fintype.card B:ℝ)) :
    prob (fun s : D × B => conflict (A s.1) s.2 l) ≤ 1/4 := by
  let C := band V l ×ˢ band V l
  let p (s : D × B) (e : Finset V × Finset V) := MonotoneClique.fault (A s.1) s.2 e.1 e.2
  refine (avg_union C p).trans ?_
  refine (sum_le_sum (fun e he => a.fault
    (mem_band.mp (mem_product.mp he).1) (mem_band.mp (mem_product.mp he).2))).trans ?_
  have h : (C.card:ℝ) ≤ ((Fintype.card V:ℝ)+1)^(l+l) := by
    rw [pow_add]
    unfold C
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (band_card V l) (band_card V l)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

end

/-! ### Transversal -/

section
variable {I J D B X : Type} [Fintype I] [Fintype J] [Fintype D] [Nonempty D]
    [AddCommGroup B] [Fintype B] {A : D → I × J → B} {k l : ℕ}

def listSum (A : I × J → B) (j : I → J) := ∑ i, A (i,j i)

def Feasible (A : I × J → B) (b : B) : Bit (Bit (I × J)) :=
  fun z => ∃ j : I → J, (∀ i, z (i,j i)) ∧ listSum A j = b

def choiceSet (j : I → J) := univ.map (⟨fun i => (i,j i),
  fun _ _ h => congrArg Prod.fst h⟩ : I ↪ I × J)

omit [Fintype J] in
theorem choice_injective : Function.Injective (choiceSet (I:=I) (J:=J)) := by
  intro a b h
  funext i
  have m : (i,a i) ∈ choiceSet b := by
    rw [← h]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨w,_,e⟩ := mem_map.mp m
  change (w,b w) = (i,a i) at e
  exact (congrArg Prod.snd e).symm.trans (congrArg b (congrArg Prod.fst e))

omit [Fintype J] [Fintype B] in
theorem list_choice (A : I × J → B) (j : I → J) :
    codeSum A (choiceSet j) = listSum A j := by rw [codeSum,choiceSet,sum_map]; rfl

omit [Fintype J] [Nonempty D] in
theorem AlmostFree.transversal (a : AlmostFree A (Fintype.card I)) :
    Universal (fun d => listSum (A d)) := by
  intro i j ne
  have e := a (choiceSet i) (choiceSet j) (by simp [choiceSet]) (by simp [choiceSet])
    (fun t => ne (choice_injective t))
  simpa only [list_choice] using e

structure Scale (I J B : Type) [Fintype I] [Fintype J] [Fintype B] (k : ℕ) : Prop where
  pos : 2 ≤ k
  rows : 128*k ≤ Fintype.card I
  options : 2^60*k ≤ Fintype.card J
  bias : 8*(Fintype.card (I × J)+1)^(256*k) ≤ Fintype.card B
  lists : 16*(Fintype.card (I × J)+1)^(2*k) * Fintype.card B * Fintype.card J^(2*k) ≤
    Fintype.card (I → J)

variable [Nonempty J]

omit [AddCommGroup B] in
theorem Scale.count (a : Scale I J B k) :
    16*((Fintype.card (I × J):ℝ)+1)^(2*k) ≤ ceilingLoad I J B (2*k) := by
  have b : 0 < Fintype.card B := by
    have e := a.bias
    exact lt_of_lt_of_le (by positivity) e
  rw [ceilingLoad,targetCount,card_univ,inv_pow,mul_assoc,← mul_inv,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),← mul_assoc]
  exact_mod_cast a.lists

variable [Fintype X] [Nonempty X]

theorem AlmostFree.hard (a : AlmostFree A (Fintype.card I)) (scale : Scale I J B k)
    (p : Parity B X) :
    ∃ d b, ∀ s, Randomized query (Feasible (A d) b) s 0 → 2^k < s := by
  have h : AlmostFree A (64*(2*k)) := by
    have m : 64*(2*k) ≤ Fintype.card I := by have := scale.rows; omega
    exact fun S T z w => a S T (z.trans m) (w.trans m)
  have e := h.clean (by
    rw [show 64*(2*k)+64*(2*k) = 256*k by omega]
    exact_mod_cast scale.bias)
  obtain ⟨s,u,v⟩ := possible (a.transversal.light scale.count) e
  have := has_bucket u
  have := p.rejects (target_ne v)
  let y := positiveInput (fun d => listSum (A d)) s
  let x := negativeInput p (A s.1) s.2
  have z : Test x y (2^36*k) k := by
    refine ⟨sparse_bucket u ?_,p.orth v,scale.pos,?_⟩
    · have := scale.options
      norm_num
      omega
    norm_num
    omega
  refine ⟨s.1,s.2,fun _ t => z.hard ?_ ?_ t⟩
  · intro j
    exact ⟨j.val,fun _ => rfl,j.property⟩
  rintro r ⟨j,g,m⟩
  exact p.obstruction (A s.1) s.2 r (fun i => (i,j i)) m g

end

end MonotoneClique

#print axioms MonotoneClique.marked_one
#print axioms MonotoneClique.Universal.two
#print axioms MonotoneClique.Universal.variance
#print axioms MonotoneClique.Universal.total
#print axioms MonotoneClique.encode_small
#print axioms MonotoneClique.band_card
#print axioms MonotoneClique.Universal.tail
#print axioms MonotoneClique.possible
#print axioms MonotoneClique.prob_options
#print axioms MonotoneClique.ext_empty
#print axioms MonotoneClique.count_extensions
#print axioms MonotoneClique.ceils
#print axioms MonotoneClique.ceiling_pos
#print axioms MonotoneClique.ceiling_step
#print axioms MonotoneClique.Universal.light
#print axioms MonotoneClique.load_all
#print axioms MonotoneClique.load_flags
#print axioms MonotoneClique.load_min
#print axioms MonotoneClique.has_bucket
#print axioms MonotoneClique.load_max
#print axioms MonotoneClique.sparse_bucket
#print axioms MonotoneClique.Parity.sq
#print axioms MonotoneClique.Parity.zero
#print axioms MonotoneClique.Parity.sub
#print axioms MonotoneClique.Parity.sum
#print axioms MonotoneClique.Parity.rejects
#print axioms MonotoneClique.Parity.restricted
#print axioms MonotoneClique.Parity.obstruction
#print axioms MonotoneClique.Parity.test_sign
#print axioms MonotoneClique.target_ne
#print axioms MonotoneClique.Parity.orth
#print axioms MonotoneClique.AlmostFree.fault
#print axioms MonotoneClique.AlmostFree.clean
#print axioms MonotoneClique.choice_injective
#print axioms MonotoneClique.list_choice
#print axioms MonotoneClique.AlmostFree.transversal
#print axioms MonotoneClique.Scale.count
#print axioms MonotoneClique.AlmostFree.hard
