import Sampling
import Transfer
import LiteralBound

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Halving -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M h : ℕ}

/-- Width now counts binary digits of the bound on a witness size. -/
def Stage (W : I → Finset V) (A : Finset I) (w R M : ℕ) :=
  (∀ i ∈ A, (W i).card < 2^w) ∧
  (∀ S : Finset V, R^S.card * (A.filter fun i => S ⊆ W i).card ≤ M) ∧
  (M:ℝ) ≤ A.card + (1/2:ℝ)^(w+1)*M

def firstTerm (W : I → Finset V) (A : Finset I) (x : Bit V) :=
  if h : accepts W A x then W h.choose else ∅

theorem Stage.first_size (z : Stage W A w R M) (x : Bit V) :
    (firstTerm W A x).card < 2^w := by
  unfold firstTerm
  split
  next a => exact z.1 _ a.choose_spec.1
  simp

theorem first_held (W : I → Finset V) (A : Finset I) (x : Bit V) :
    holds x (firstTerm W A x) := by
  unfold firstTerm
  split
  next a => exact a.choose_spec.2
  simp [holds]

/-- A minimal fragment is recoverable as a subset of a predetermined witness. -/
theorem recover_fragment (c : C) (q : V → C) {i : I} (u : i ∈ A)
    (d : ¬saves W A h (mask c q) i) :
    ∃ S ⊆ W i, h ≤ S.card ∧ S ⊆ firstTerm W A (mask c (forceOn c S q)) := by
  let P (S : Finset V) := accepts W A (fun v => v ∈ S ∨ mask c q v)
  let D := (W i).powerset.filter P
  have b : W i ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, i,u,fun _ a => Or.inl a⟩
  obtain ⟨S,m,j⟩ := exists_min_image D Finset.card ⟨_,b⟩
  obtain ⟨s,p⟩ := mem_filter.mp m
  have v := mem_powerset.mp s
  let t := mask c (forceOn c S q)
  have a : accepts W A t := p.increase fun l => (mask_force c S q l).mpr
  let T := firstTerm W A t
  have n : S ∩ T ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans inter_subset_left v),a.choose,a.choose_spec.1,?_⟩
    intro l e
    have y : l ∈ T := by simpa [T,firstTerm,a] using e
    exact ((mask_force c S q l).mp (first_held W A t l y)).imp_left fun g => mem_inter.mpr ⟨g,y⟩
  refine ⟨S,v,le_of_not_gt fun r => d ⟨_,v,r,p⟩,?_⟩
  have w := eq_of_subset_of_card_le inter_subset_left (j _ n)
  exact inter_eq_left.mp w

end

/-! ### Recover Cost -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M h : ℕ}

variable [Fintype V] [Fintype C] [Nonempty C]

def pieces (V : Type) [Fintype V] (h : ℕ) := univ.filter (fun S : Finset V => h ≤ S.card)

def fitsPiece (W : I → Finset V) (A : Finset I) (c : C) (S : Finset V) (q : V → C) :=
  flag (S ⊆ firstTerm W A (mask c q))

omit [Fintype C] [Nonempty C] in
theorem loose_le (W : I → Finset V) (A : Finset I) (c : C) (q : V → C) (h : ℕ) :
    wasted W A h (mask c q) ≤
      ∑ S ∈ pieces V h, ((A.filter fun i => S ⊆ W i).card:ℝ) *
        fitsPiece W A c S (forceOn c S q) := by
  unfold wasted
  have e (S : Finset V) : ((A.filter fun i => S ⊆ W i).card:ℝ) = ∑ i ∈ A, flag (S ⊆ W i) :=
    by
      rw [count_flags]
      congr 2
      ext
      simp
  simp_rw [e,sum_mul]
  rw [sum_comm (s:=pieces V h)]
  apply sum_le_sum
  intro i u
  refine (flag_mono (fun t => ?_)).trans ((flag_exists (E:=pieces V h)
    (p:=fun S => S ⊆ W i ∧ S ⊆ firstTerm W A (mask c (forceOn c S q)))).trans_eq ?_)
  · obtain ⟨S,e,b,f⟩ := recover_fragment c q u t
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,b⟩,e,f⟩
  simp only [flag_and,fitsPiece]

theorem Stage.charge (z : Stage W A w R M) (c : C) (r : 256*Fintype.card C ≤ R) (s : h ≤ S.card) :
    ((A.filter fun i => S ⊆ W i).card:ℝ) *
      avg (fun q => fitsPiece W A c S (forceOn c S q)) ≤
      (1/256:ℝ)^h*M * avg (fitsPiece W A c S) := by
  let n := (A.filter fun i => S ⊆ W i).card
  have e : (Fintype.card C:ℝ) ≤ 1/256*R := by
    have : (256:ℝ)*Fintype.card C ≤ R := by exact_mod_cast r
    linarith
  have t : (R:ℝ)^S.card*n ≤ M := by exact_mod_cast z.2.1 S
  have u : (n:ℝ)*(Fintype.card C:ℝ)^S.card ≤ (1/256:ℝ)^h * M := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e S.card)
      (Nat.cast_nonneg n)).trans ?_
    rw [mul_pow,mul_comm (n:ℝ),mul_assoc]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) s) t
      (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (avg_force c (fitsPiece W A c S) (fun _ => flag_nn _) S) (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right u (avg_nn fun _ => flag_nn _)

end

/-! ### Stage Loss -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M h : ℕ}

variable [Fintype V] [Fintype C] [Nonempty C]

omit [Fintype C] [Nonempty C] in
theorem Stage.pieces_bound (z : Stage W A w R M) (h : ℕ) (c : C) (q : V → C) :
    ∑ S ∈ pieces V h, fitsPiece W A c S q ≤ (2:ℝ)^(2^w) := by
  let T := firstTerm W A (mask c q)
  have u : ((pieces V h).filter fun S => S ⊆ T) ⊆ T.powerset :=
    fun _ e => mem_powerset.mpr (mem_filter.mp e).2
  have a := card_le_card u
  rw [card_powerset] at a
  unfold fitsPiece
  rw [count_flags]
  have t : ((pieces V h).filter fun S => S ⊆ T).card ≤ 2^(2^w) :=
    a.trans (Nat.pow_le_pow_right (by decide) (z.first_size _).le)
  norm_cast
  refine le_trans (le_of_eq ?_) t
  congr 1
  ext
  simp [T]

theorem Stage.loss (z : Stage W A (w+1) R M) (c : C) (r : 256*Fintype.card C ≤ R) :
    avg (fun q => wasted W A (2^w) (mask c q)) ≤ (1/64:ℝ)^(2^w)*M := by
  refine (avg_mono (fun q => loose_le W A c q (2^w))).trans ?_
  rw [avg_sum (pieces V (2^w)) (fun q S => ((A.filter fun i => S ⊆ W i).card:ℝ) *
    fitsPiece W A c S (forceOn c S q))]
  simp_rw [avg_mul]
  refine (sum_le_sum (s:=pieces V (2^w)) (fun S s => z.charge c r (mem_filter.mp s).2)).trans ?_
  rw [← mul_sum,← avg_sum (pieces V (2^w)) (fun q S => fitsPiece W A c S q)]
  refine (mul_le_mul_of_nonneg_left (avg_upper (z.pieces_bound _ c)) (by positivity)).trans_eq ?_
  rw [mul_right_comm,pow_succ' 2 w,pow_mul,← mul_pow]
  norm_num

theorem Stage.fail (z : Stage W A (w+1) R M) (c : C) (r : 256*Fintype.card C ≤ R) (p : 0 < M) :
    avg (fun y => flag ((1/2:ℝ)^(w+2)*M < wasted W A (2^w) (mask c y))) ≤ 1/4 := by
  apply (mul_le_mul_iff_right₀ (show 0 < (1/2:ℝ)^(w+2)*M by positivity)).mp
  rw [← avg_mul]
  refine (avg_mono (g:=fun y => wasted W A (2^w) (mask c y)) ?_).trans ((z.loss c r).trans ?_)
  · intro y
    by_cases k : (1/2:ℝ)^(w+2)*M < wasted W A (2^w) (mask c y)
    · rw [flag_yes k,mul_one]
      exact le_of_lt k
    rw [flag_no k,mul_zero]
    exact sum_nonneg fun _ _ => flag_nn _
  rw [mul_right_comm _ (M:ℝ),show (1/64:ℝ) = (1/2)^6 by norm_num,← pow_mul,
    show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_add]
  have := Nat.lt_two_pow_self (n:=w)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end

/-! ### Log Hit -/

section
variable {V C I : Type} {S T : Finset V} {x y : Bit V}
    {A : Finset I} {W : I → Finset V} {w R M h : ℕ}

theorem Stage.peel (z : Stage W A (w+1) R M) (h : ¬((1/2:ℝ)^(w+2)*M < wasted W A (2^w) x)) :
    ∃ (B : Finset I) (U : I → Finset V), Stage U B w R M ∧
      ∀ y, accepts U B y → accepts W A (fun v => x v ∨ y v) := by
  let B := A.filter (saves W A (2^w) x)
  have u (i : I) : ∃ T, i ∈ B → T ⊆ W i ∧ T.card < 2^w ∧
      accepts W A (fun v => v ∈ T ∨ x v) := by
    by_cases t : i ∈ B
    · obtain ⟨T,a,b,c⟩ := (mem_filter.mp t).2
      exact ⟨T,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun e => False.elim (t e)⟩
  choose U good using u
  refine ⟨B,U,⟨fun i a => (good i a).2.1,?_,?_⟩,?_⟩
  · intro S
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (z.2.1 S)
    intro i hi
    obtain ⟨iB,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp iB).1,Subset.trans t (good _ iB).1⟩
  · have q := z.2.2
    obtain e := waste_card A W (2^w) x
    unfold B
    rw [pow_succ _ (w+1)] at q h
    linarith
  rintro y ⟨i,e,v⟩
  apply (good _ e).2.2.increase
  exact fun _ => Or.rec (fun t => Or.inr (v _ t)) Or.inl


theorem Stage.zero (z : Stage W A 0 R M) (p : 0 < M) (x : Bit V) : accepts W A x := by
  have a : Ready W A 0 R M := ⟨fun i u => Nat.le_of_lt_succ (z.1 i u),z.2⟩
  exact a.zero p x

variable [Fintype V] [Fintype C] [Nonempty C]

theorem Stage.repeat (z : Stage W A w R M) (c : C) (e : 256*Fintype.card C ≤ R)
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
          leftOver w n + leftOver (w+1) n * flag (((1/2:ℝ)^(w+2)*M < wasted W A (2^w) (mask c y))) := by
        by_cases h : ((1/2:ℝ)^(w+2)*M < wasted W A (2^w) (mask c y))
        · rw [flag_yes h,mul_one]
          exact (residual_le _ _ _ _ _).trans ((ih z).trans (le_add_of_nonneg_left a))
        rw [flag_no h,mul_zero,add_zero]
        obtain ⟨B,U,u,t⟩ := z.peel h
        exact le_trans (avg_mono fun _ => flag_mono (mt (t _))) (ih u)
      refine (avg_mono l).trans ?_
      rw [avg_add,avg_const,avg_mul]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (z.fail c e p) b)).trans_eq ?_
      unfold leftOver
      ring


theorem log_hit (z : Spread R A W) (n : A.Nonempty) (l : ∀ i ∈ A, (W i).card < 2^w)
    (p : 0 < w) (r : 2^32*w ≤ R) :
    avg (fun y => flag (¬accepts W A (mask (0 : Hue) y))) ≤ rho (8*w) := by
  let D := Fin (2^24*w)
  have : Nonempty D := Fin.pos_iff_nonempty.mp (by positivity)
  have y : Stage W A w R A.card := ⟨l,z,le_add_of_nonneg_right (by positivity)⟩
  have m : 10*w * Fintype.card Hue ≤ Fintype.card D := by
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

end

/-! ### Log Transfer -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] {L w R : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {P : X → Prop} {Q : Y → Prop}
    {A : Finset I} {W : I → Finset V}
variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem Frame.simple (o : Frame x y L) (hq : avg (fun w => flag (Q w)) ≤ rho (8*w)) :
    avg (mass x y (fun _ => ∅) P Q L) ≤ rho (4*w) := by
  let g (S : Finset V) (i : X) := flag (P i)*signs x S i
  let h (S : Finset V) (j : Y) := flag (Q j)*rare y S j
  have e : mass x y (fun _ => ∅) P Q L = kernel (band V (64*L)) scale g h := by
    ext
    simp [mass,kernel,summand,masked,boost,g,h]
  rw [e]
  refine (bound_kernel (A:=1) (B:=1) (D:=rho (4*w)) zero_le_one zero_le_one
    (rho_pos _).le ?_ ?_ ?_).trans_eq (by ring)
  · intro S _
    rw [scale,abs_of_pos (rho_pos _)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · refine (o.left.bessel (fun i => flag (P i))).trans ?_
    simp only [flag_sq,one_pow]
    exact avg_upper fun _ => flag_le _
  refine (o.right.bessel (fun j => flag (Q j))).trans ?_
  simp only [flag_sq]
  rw [sq,← rho_add,show 4*w+4*w=8*w by omega]
  exact hq

theorem Frame.hit (o : Frame x y L) (a : 0 < w) (u : w ≤ L)
    {F : Family V} (f : Short L F)
    (e : avg (fun j => flag (¬seen F (y j))) ≤ rho (8*w)) :
    avg (fun i => flag (¬seen F (x i))) ≤ rho (3*w) := by
  let P i := ¬seen F (x i)
  let W j := pick F (y j)
  have b j : (W j).card ≤ L := f.picked _
  have m := mass_split x y (fun _ => ∅) P (fun _ => True) (fun j => seen F (y j)) L
  simp only [true_and,not_true] at m
  rw [o.integral] at m
  have z : mass x y (fun _ => ∅) P (fun _ => False) L = fun _ => 0 := by
    ext
    simp [mass,summand]
  rw [z,avg_const,add_zero] at m
  refine m.trans_le ((add_le_add (o.simple e) (o.missingRight (by simp) b
    (by simp [holds]) (fun _ _ => pick_held _ _) ?_)).trans ?_)
  · intro i j p q h
    exact p ⟨_,pick_mem q,h⟩
  have d := rho_antitone (show 3*w+1 ≤ 4*w by omega)
  have c := rho_antitone (show 3*w+1 ≤ 291*L by omega)
  rw [rho_add] at d c
  have t : rho 1 = 1/2 := by simp [rho]
  rw [t] at d c
  linarith

end

/-! ### Log Sample -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] {L w R : ℕ}
    {x : X → Bit V} {y : Y → Bit V} {P : X → Prop} {Q : Y → Prop}
    {A : Finset I} {W : I → Finset V}
variable [Nonempty X]

theorem log_sample (o : Orthogonal (band V (64*L)) (signs x))
    (z : Spread R A W) (n : A.Nonempty) (l : ∀ i ∈ A, (W i).card ≤ L)
    (p : 0 < w) (u : w ≤ L) (j : L < 2^w) (r : 2^32*w ≤ R) :
    avg (fun i => flag (¬accepts W A (x i))) ≤ rho (3*w) := by
  let F := A.image W
  have t : Short L F := by
    intro T e
    obtain ⟨i,a,rfl⟩ := mem_image.mp e
    exact l _ a
  have a : Frame x (@dual V) L := ⟨o,rare_orthogonal _⟩
  simp_rw [accepts_image]
  refine a.hit p u t ?_
  rw [twin_avg]
  refine avg_upper fun y => le_trans (avg_mono ?_)
    (log_hit z n (fun i h => (l _ h).trans_lt j) p r)
  exact fun v => flag_mono fun g b => g ((accepts_image _ _ _).mp
    (b.increase (twin_right y v)))

end

/-! ### Condition -/

section
variable {V X : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {U S T : Finset V} {k : ℕ}

abbrev SectionAt (x : X → Bit V) (U : Finset V) := {i // holds (x i) U}

omit [Fintype V] [Nonempty X] in
theorem section_mean (x : X → Bit V) (U : Finset V) (f : X → ℝ) :
    prob (fun i => holds (x i) U) * avg (fun i : SectionAt x U => f i.val) =
    avg (fun i => flag (holds (x i) U) * f i) := by
  let A := univ.filter fun i => holds (x i) U
  have e : (∑ i, flag (holds (x i) U) * f i) = ∑ i : SectionAt x U, f i.val := by
    rw [← sum_subtype A (p:=fun i => holds (x i) U) (by simp [A]) f]
    simp [A,sum_filter,flag,ite_mul]
  rw [prob,avg,avg,avg,e,count_flags]
  have h : A.card = Fintype.card (SectionAt x U) := (Fintype.card_subtype _).symm
  change (A.card:ℝ) / _ * _ = _
  rw [h]
  by_cases z : Nonempty (SectionAt x U)
  · field_simp
  have : IsEmpty (SectionAt x U) := not_nonempty_iff.mp z
  simp

omit [Fintype V] [Fintype X] [Nonempty X] in
theorem holds_expand (x : X → Bit V) (U : Finset V) (i : X) :
    (2:ℝ)^U.card * flag (holds (x i) U) = ∑ T ∈ U.powerset, signs x T i := by
  unfold signs
  rw [← prod_one_add]
  by_cases a : holds (x i) U
  · rw [flag_yes a,mul_one,← prod_const (s:=U)]
    exact prod_congr rfl (fun j e => by simp [signBit,a j e]; norm_num)
  unfold holds at a
  obtain ⟨j,h,v⟩ := not_forall₂.mp a
  rw [flag_no (show ¬holds (x i) U from a),mul_zero,prod_eq_zero h]
  simp [signBit,v]

theorem section_prob (o : Orthogonal (band V k) (signs x)) (p : U.card ≤ k) :
    (2:ℝ)^U.card * prob (fun i => holds (x i) U) = 1 := by
  rw [prob,← avg_mul]
  simp_rw [holds_expand]
  rw [avg_sum U.powerset (fun i T => signs x T i)]
  have a (T : Finset V) (m : T ∈ U.powerset) (u : T ≠ ∅) : avg (signs x T) = 0 := by
    have z := o.zero T (mem_band.mpr ((card_le_card (mem_powerset.mp m)).trans p)) ∅
      (mem_band.mpr (by simp)) u
    simpa only [dot,show signs x ∅ = fun _ => 1 by ext; simp [signs],mul_one] using z
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) a]
  exact (congrArg avg (show signs x ∅ = fun _ => 1 by ext; simp [signs])).trans (avg_const _)

end

/-! ### Section Signs -/

section
variable {V X : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {U S T : Finset V} {k : ℕ}

omit [Fintype V] [Fintype X] [Nonempty X] in
theorem sign_one (x : X → Bit V) (S : Finset V) (v : X) :
    signs x S v * signs x S v = 1 := by
  unfold signs
  rw [← prod_mul_distrib]
  exact prod_eq_one (fun i _ => by unfold signBit; split <;> norm_num)

theorem section_dot (o : Orthogonal (band V k) (signs x))
    (u : U.card + S.card ≤ k) (v : T.card ≤ k)
    (a : Disjoint S U) (b : Disjoint T U) (h : S ≠ T) :
    avg (fun i : SectionAt x U => signs x S i.val * signs x T i.val) = 0 := by
  have r := section_prob o (show U.card ≤ k by omega)
  apply (mul_left_cancel₀ (show (2:ℝ)^U.card * prob (fun i => holds (x i) U) ≠ 0 from
    by rw [r]; exact one_ne_zero))
  rw [mul_zero,mul_assoc,section_mean x U (fun i => signs x S i * signs x T i),← avg_mul]
  have t (i : X) :
      (2:ℝ)^U.card * (flag (holds (x i) U) * (signs x S i * signs x T i)) =
      ∑ J ∈ U.powerset, signs x (J ∪ S) i * signs x T i := by
    rw [← mul_assoc,holds_expand,sum_mul]
    apply sum_congr rfl
    intro J m
    have l := a.symm.mono_left (mem_powerset.mp m)
    simp only [signs,prod_union l,mul_assoc]
  simp_rw [t]
  rw [avg_sum U.powerset (fun i J => signs x (J ∪ S) i * signs x T i)]
  apply sum_eq_zero
  intro J m
  have d := mem_powerset.mp m
  have z := (card_union_le J S).trans ((Nat.add_le_add_right (card_le_card d) _).trans u)
  refine o.zero _ (mem_band.mpr z) _ (mem_band.mpr v) ?_
  intro e
  have l : J ⊆ T := e ▸ (show J ⊆ J ∪ S from subset_union_left)
  have q : J = ∅ := eq_empty_of_forall_notMem fun i j => disjoint_left.mp b (l j) (d j)
  exact h (by simpa [q] using e)

def resample (x : X → Bit V) (U : Finset V) (i : SectionAt x U × X) : Bit V :=
  fun j => if j ∈ U then x i.2 j else x i.1.val j

omit [Fintype V] [Fintype X] [Nonempty X] in
theorem resample_sign (x : X → Bit V) (U S : Finset V) (i : SectionAt x U × X) :
    signs (resample x U) S i = signs x (S \ U) i.1.val * signs x (S ∩ U) i.2 := by
  have h : Disjoint (S \ U) (S ∩ U) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2
  have e : (S \ U) ∪ (S ∩ U) = S := by ext; simp; tauto
  conv => lhs; arg 2; rw [← e]
  unfold signs
  rw [prod_union h]
  congr 1
  · exact prod_congr rfl fun i a => by simp [resample,(mem_sdiff.mp a).2]
  exact prod_congr rfl fun i a => by simp [resample,(mem_inter.mp a).2]

end

/-! ### Resampling -/

section
variable {V X : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {U S T : Finset V} {k : ℕ}

theorem resample_orth {m : ℕ} (o : Orthogonal (band V k) (signs x)) (h : U.card + m ≤ k) :
    Orthogonal (band V m) (signs (resample x U)) := by
  have a : Nonempty (SectionAt x U) := by
    obtain ⟨i,v⟩ := covers_of_orthogonal o U (by omega)
    exact ⟨i,v⟩
  constructor
  · exact fun S _ => avg_upper fun i => (sign_one _ S i).le
  intro S l T t e
  have b := mem_band.mp l
  have c := mem_band.mp t
  let f (i : SectionAt x U) := signs x (S \ U) i.val * signs x (T \ U) i.val
  let g (i : X) := signs x (S ∩ U) i * signs x (T ∩ U) i
  have z : dot (signs (resample x U) S) (signs (resample x U) T) = avg f * avg g := by
    have eq (i : SectionAt x U × X) :
        signs (resample x U) S i * signs (resample x U) T i = f i.1 * g i.2 := by
      rw [resample_sign,resample_sign]
      unfold f g
      ring
    unfold dot
    simp_rw [eq]
    rw [avg_pair]
    simp only [avg_mul,avg_right]
  rw [z]
  by_cases d : S ∩ U = T ∩ U
  · have n : S \ U ≠ T \ U := fun v =>
      e (by rw [← sdiff_union_inter S U,v,d,sdiff_union_inter])
    have v := (card_le_card (show S \ U ⊆ S from sdiff_subset)).trans b
    have w := (card_le_card (show T \ U ⊆ T from sdiff_subset)).trans c
    have i : avg f = 0 := section_dot o (by omega) (by omega) sdiff_disjoint sdiff_disjoint n
    rw [i,zero_mul]
  have t₁ : (S ∩ U).card ≤ k := (card_le_card inter_subset_left).trans (by omega)
  have t₂ : (T ∩ U).card ≤ k := (card_le_card inter_subset_left).trans (by omega)
  have w : avg g = 0 := o.zero _ (mem_band.mpr t₁) _ (mem_band.mpr t₂) d
  rw [w,mul_zero]

theorem conditional_loss (o : Orthogonal (band V k) (signs x)) (p : U.card ≤ k) (P : X → Prop) :
    prob (fun i : SectionAt x U => P i.val) ≤ (2:ℝ)^U.card * prob P := by
  rw [← one_mul (prob _),← section_prob o p,mul_assoc]
  erw [section_mean x U (fun i => flag (P i))]
  exact mul_le_mul_of_nonneg_left (avg_mono fun _ =>
    mul_le_of_le_one_left (flag_nn _) (flag_le _)) (by positivity)

end

end MonotoneClique

#print axioms MonotoneClique.Stage.first_size
#print axioms MonotoneClique.first_held
#print axioms MonotoneClique.recover_fragment
#print axioms MonotoneClique.loose_le
#print axioms MonotoneClique.Stage.charge
#print axioms MonotoneClique.Stage.pieces_bound
#print axioms MonotoneClique.Stage.loss
#print axioms MonotoneClique.Stage.fail
#print axioms MonotoneClique.Stage.peel
#print axioms MonotoneClique.Stage.zero
#print axioms MonotoneClique.Stage.repeat
#print axioms MonotoneClique.log_hit
#print axioms MonotoneClique.Frame.simple
#print axioms MonotoneClique.Frame.hit
#print axioms MonotoneClique.log_sample
#print axioms MonotoneClique.section_mean
#print axioms MonotoneClique.holds_expand
#print axioms MonotoneClique.section_prob
#print axioms MonotoneClique.sign_one
#print axioms MonotoneClique.section_dot
#print axioms MonotoneClique.resample_sign
#print axioms MonotoneClique.resample_orth
#print axioms MonotoneClique.conditional_loss
