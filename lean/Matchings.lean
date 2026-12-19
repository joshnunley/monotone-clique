import Packing

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Maximal -/

section
theorem maximal_set {α : Type} [Fintype α] (P : α → Prop) (r : α → α → Prop)
    (symm : ∀ x y, r x y → r y x) :
    ∃ A : Finset α, (∀ x ∈ A, P x) ∧ (A:Set α).Pairwise r ∧
      ∀ x, P x → (∀ y ∈ A, r x y) → x ∈ A := by
  let s := univ.filter fun A : Finset α => (∀ x ∈ A, P x) ∧ (A:Set α).Pairwise r
  obtain ⟨A,a,c⟩ := exists_max_image s card ⟨∅,by simp [s]⟩
  obtain ⟨u,v⟩ := (mem_filter.mp a).2
  refine ⟨A,u,v,?_⟩
  intro x h m
  by_contra z
  have t : insert x A ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i d
      rcases mem_insert.mp d with rfl|d
      · exact h
      exact u _ d
    let : Std.Symm r := ⟨symm⟩
    rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨v,fun y d _ => m y d⟩
  have := c _ t
  rw [card_insert_of_notMem z] at this
  omega

end

/-! ### Grid Ball -/

section
variable {q d a b : ℕ}

abbrev Grid (q d : ℕ) := Fin d → Fin q
abbrev PairGrid (q d : ℕ) := Grid q d × Grid q d

def offset (x y : Fin q) : ℕ := (x.val-y.val)+(y.val-x.val)
def distanceSq (x y : Grid q d) : ℕ := ∑ i, offset (x i) (y i) ^ 2
def smallBall (x : Grid q d) := univ.filter (fun y => distanceSq x y ≤ 2*d)

theorem distance_sym (x y : Grid q d) : distanceSq x y = distanceSq y x := by
  unfold distanceSq
  exact sum_congr rfl fun _ _ => by unfold offset; rw [add_comm]

theorem offset_cast (x y : Fin q) :
    (offset x y : ℝ)^2 = ((x.val:ℝ) - y.val)^2 := by
  unfold offset
  rcases le_total x.val y.val with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem geom_axis (q : ℕ) : ∑ i : Fin q, (1/2:ℝ)^i.val ≤ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← sum_mul]
    linarith

theorem offset_sum (x : Fin q) : ∑ y, (1/2:ℝ)^(offset x y ^ 2) ≤ 4 := by
  let f (p : Bool × Fin q) := (1/2:ℝ)^p.2.val
  let e : Fin q ↪ Bool × Fin q :=
    ⟨fun y => (decide (y.val ≤ x.val),⟨offset x y,by unfold offset;omega⟩),by
      intro y z h
      have u := decide_same (a:=y.val ≤ x.val) (b:=z.val ≤ x.val) (congrArg Prod.fst h)
      have v : offset x y = offset x z := congrArg (fun w => w.2.val) h
      unfold offset at v
      rw [eq_iff_iff] at u
      omega⟩
  calc
    _ ≤ ∑ y, f (e y) := sum_le_sum (fun y _ =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    _ = ∑ p ∈ univ.map e, f p := (sum_map _ _ f).symm
    _ ≤ ∑ p, f p := sum_le_univ_sum_of_nonneg (fun _ => by unfold f; positivity)
    _ ≤ 4 := by
      simp only [Fintype.sum_prod_type,f,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
      norm_num
      linarith [geom_axis q]

theorem grid_ball (x : Grid q d) : (smallBall x).card ≤ 16^d := by
  let f (i : Fin d) (y : Fin q) := (1/2:ℝ)^(offset (x i) y ^ 2)
  have h : ((smallBall x).card:ℝ)*(1/2:ℝ)^(2*d) ≤ 4^d := calc
    _ = ∑ _y ∈ smallBall x, (1/2:ℝ)^(2*d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ smallBall x, ∏ i, f i (y i) := by
      apply sum_le_sum
      intro y u
      unfold f
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp u).2
    _ ≤ ∑ y : Grid q d, ∏ i, f i (y i) := sum_le_univ_sum_of_nonneg (f:=fun y : Grid q d => ∏ i, f i (y i)) fun _ =>
      prod_nonneg fun _ _ => by unfold f;positivity
    _ = ∏ i, ∑ z, f i z := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : Fin d, (4:ℝ) := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => by unfold f;positivity) (fun i _ => offset_sum (x i))
    _ = 4^d := by rw [prod_const,card_univ,Fintype.card_fin]
  suffices ((smallBall x).card:ℝ) ≤ 16^d by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1/2:ℝ)^(2*d) by positivity)
  rw [pow_mul,← mul_pow,show (16:ℝ)*(1/2)^2 = 4 by norm_num]
  simpa only [pow_mul] using h

end

/-! ### Grid Pattern -/

section
variable {q d a b : ℕ}

abbrev Midpoint (q d : ℕ) := Fin d → Fin (2*q)

def midpointOf (p : PairGrid q d) : Midpoint q d :=
  fun i => ⟨(p.1 i).val + (p.2 i).val,by omega⟩

variable {p z : PairGrid q d}

theorem midpoint_eq (h : midpointOf p = midpointOf z) (i : Fin d) :
    (p.1 i).val + (p.2 i).val = (z.1 i).val + (z.2 i).val :=
  congrArg Fin.val (congrFun h i)

theorem midpoint_inj (h : midpointOf p = midpointOf z) (e : p.1 = z.1 ∨ p.2 = z.2) :
    p = z := by
  rcases e with e|e
  · apply Prod.ext e
    funext i
    have := midpoint_eq h i
    rw [e] at this
    omega
  refine Prod.ext ?_ e
  funext i
  have := midpoint_eq h i
  rw [e] at this
  omega

theorem midpoint_cross (h : midpointOf p = midpointOf z) :
    2*(distanceSq p.1 z.2 : ℝ) + 2*(distanceSq p.1 z.1 : ℝ) =
      (distanceSq p.1 p.2 : ℝ) + (distanceSq z.1 z.2 : ℝ) := by
  simp only [distanceSq,Nat.cast_sum,Nat.cast_pow,offset_cast,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a : ((p.1 i).val:ℝ)+(p.2 i).val = ((z.1 i).val:ℝ)+(z.2 i).val :=
    by exact_mod_cast midpoint_eq h i
  rw [show ((p.2 i).val:ℝ) = ((z.1 i).val:ℝ)+(z.2 i).val-(p.1 i).val by linarith]
  ring

end

/-! ### Variance Grid -/

section
variable {C : Type} [Fintype C] [Nonempty C] {d : ℕ} {b : ℝ}

theorem centered_grid (f : C → ℝ) (h : avg f = 0) (cap : ∀ x, f x ^ 2 ≤ b) :
    avg (fun y : Fin d → C => (∑ i, f (y i))^2) ≤ d*b := by
  have pair (i j : Fin d) (hne : j ≠ i) :
      avg (fun y : Fin d → C => f (y i)*f (y j)) = 0 := by
    rw [← avg_resample i]
    simp only [Function.update_self,Function.update_of_ne hne]
    have e (y : Fin d → C) : avg (fun z => f z*f (y j)) = 0 := by
      simp_rw [mul_comm _ (f (y j))]
      rw [avg_mul,h,mul_zero]
    simp only [e,avg_const]
  simp only [sq,sum_mul_sum]
  rw [avg_sum]
  calc
    _ ≤ ∑ _i : Fin d, b := by
      apply sum_le_sum
      intro i _
      rw [avg_sum,sum_eq_single i (fun j _ u => pair i j u) (by simp)]
      exact avg_upper fun y => by simpa only [sq] using cap (y i)
    _ = d*b := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem grid_deviations {f : C → ℝ} {B : ℝ} (a : ∀ x, 0 ≤ f x) (t : ∀ x, f x ≤ B) :
    avg (fun y : Fin d → C => (∑ i, f (y i) - (d:ℝ)*avg f)^2) ≤ d*B^2 := by
  let g := fun x => f x - avg f
  have h : avg g = 0 := by unfold g;rw [avg_sub,avg_const,sub_self]
  have c (x : C) : g x^2 ≤ B^2 := by
    have v := avg_nn a
    have u := avg_upper t
    unfold g
    nlinarith [a x,t x]
  have e (y : Fin d → C) : ∑ i, g (y i) = ∑ i, f (y i) - (d:ℝ)*avg f := by
    simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← e]
  exact centered_grid g h c

end

/-! ### Grid Center -/

section
variable {q d a b : ℕ}

def axisSq (z : Fin q × Fin q) := (offset z.1 z.2 : ℝ)^2

def gridMean (q d : ℕ) := (d:ℝ)*avg (axisSq (q:=q))

def typical (p : PairGrid q d) : Prop :=
  gridMean q d - d ≤ (distanceSq p.1 p.2:ℝ) ∧
    (distanceSq p.1 p.2:ℝ) ≤ gridMean q d + d

def centerGrid (q d : ℕ) := univ.filter (typical (q:=q) (d:=d))

variable [NeZero q]

theorem distance_deviation :
    avg (fun p : PairGrid q d => ((distanceSq p.1 p.2:ℝ) - gridMean q d)^2) ≤ d*(q:ℝ)^4 := by
  let e : PairGrid q d ≃ (Fin d → Fin q × Fin q) :=
    ⟨fun p i => (p.1 i,p.2 i),fun p => (fun i => (p i).1,fun i => (p i).2),
      fun _ => rfl,fun _ => rfl⟩
  have z (x : Fin q × Fin q) : axisSq x ≤ (q:ℝ)^2 := by
    have a : offset x.1 x.2 ≤ q := by unfold offset;omega
    unfold axisSq
    exact_mod_cast Nat.pow_le_pow_left a 2
  have w := grid_deviations (d:=d) (fun x => sq_nonneg _) z
  rw [← pow_mul] at w
  refine Eq.trans_le (avg_iso e _ _ ?_) w
  intro x
  simp only [gridMean,distanceSq,Nat.cast_sum,Nat.cast_pow]
  rfl

theorem grid_many (h : 2*q^4 ≤ d) :
    Fintype.card (Grid q d)^2 ≤ 2*(centerGrid q d).card := by
  have qp : 0 < q := NeZero.pos _
  have dp : 0 < d := lt_of_lt_of_le (by positivity) h
  have z (p : PairGrid q d) :
      (d:ℝ)^2*(1-flag (typical p)) ≤ ((distanceSq p.1 p.2:ℝ)-gridMean q d)^2 := by
    by_cases u : typical p
    · rw [flag_yes u,sub_self,mul_zero]
      exact sq_nonneg _
    rw [flag_no u,sub_zero,mul_one]
    unfold typical at u
    rcases not_and_or.mp u with e|e <;> nlinarith
  have v := (avg_mono z).trans distance_deviation
  rw [avg_mul,avg_sub,avg_const] at v
  have t : 2*(q:ℝ)^4 ≤ d := by exact_mod_cast h
  have g : (1:ℝ) ≤ 2*avg (fun p : PairGrid q d => flag (typical p)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (d:ℝ)^2 by positivity)
    linarith only [v,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg d)]
  rw [avg,count_flags,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,
    Fintype.card_prod,← sq] at g
  unfold centerGrid
  exact_mod_cast g

end

/-! ### Grid Extract -/

section
variable {q d a b : ℕ}
variable {p z : PairGrid q d} {E A B : Finset (PairGrid q d)}

def farApart (p q : PairGrid q d) : Prop := 2*d < distanceSq p.1 q.1

theorem extract_grid (h : ∀ p ∈ E, ∀ q ∈ E, midpointOf p = midpointOf q)
    (wide : a*16^d < E.card) :
    ∃ A ⊆ E, A.card = a ∧ (A:Set (PairGrid q d)).Pairwise farApart := by
  obtain ⟨A,u,v,m⟩ := maximal_set (· ∈ E) farApart (by
    intro x y;unfold farApart;rw [distance_sym];exact id)
  let f := fun p : PairGrid q d => smallBall p.1
  have t : E.card ≤ (A.biUnion f).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p d
      apply mem_biUnion.mpr
      by_contra! z
      have e (q) (l : q ∈ A) : farApart p q := by
        have := z q l
        simp only [f,smallBall,mem_filter,mem_univ,true_and,not_le] at this
        unfold farApart
        rw [distance_sym]
        exact this
      apply z p (m p d e)
      exact mem_filter.mpr ⟨mem_univ _,by simp [distanceSq,offset]⟩
    intro p b q c e
    exact midpoint_inj (h p b q c) (.inl e)
  have r := t.trans (card_biUnion_le.trans (sum_le_sum (fun p _ => grid_ball p.1)))
  rw [sum_const,smul_eq_mul] at r
  have g : a ≤ A.card := by
    by_contra! z
    exact (not_le_of_gt wide) (r.trans (Nat.mul_le_mul_right _ z.le))
  obtain ⟨B,b,d⟩ := exists_subset_card_eq g
  exact ⟨B,b.trans (show A ⊆ E from fun i g => u i g),d,v.mono b⟩


theorem grid_waste (h : 1 ≤ d) (u : a*256^d ≤ q^d) :
    4*((2*q)^d*(a*16^d)) ≤ Fintype.card (Grid q d)^2 := by
  have w : 4*32^d ≤ (256:ℕ)^d := calc
    _ ≤ 8^d*32^d := Nat.mul_le_mul_right _ ((show 4 ≤ 8 by decide).trans (Nat.le_self_pow (by omega) _))
    _ = _ := by rw [← mul_pow];rfl
  simp only [Grid,Fintype.card_fun,Fintype.card_fin]
  calc
    _ = q^d*(a*(4*32^d)) := by rw [show 32 = (2:ℕ)*16 from rfl,mul_pow,mul_pow];ring
    _ ≤ q^d*(a*256^d) := by gcongr
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ u

end

/-! ### Grid Bundles -/

section
variable {q d a b : ℕ}
variable {p z : PairGrid q d} {E A B : Finset (PairGrid q d)}


structure GridCluster (a : ℕ) (A : Finset (PairGrid q d)) : Prop where
  size : A.card = a
  center : A ⊆ centerGrid q d
  same : ∀ p ∈ A, ∀ q ∈ A, midpointOf p = midpointOf q
  gap : (A:Set (PairGrid q d)).Pairwise farApart

structure GridBundles (a : ℕ) (F : Finset (Finset (PairGrid q d))) : Prop where
  cluster : ∀ A ∈ F, GridCluster a A
  disj : (F:Set (Finset (PairGrid q d))).Pairwise Disjoint
  many : Fintype.card (Grid q d)^2 ≤ 4*F.card*a
  few : F.card*a ≤ Fintype.card (Grid q d)^2

theorem grid_packed [NeZero q] (h : 2*q^4 ≤ d) (pos : 0 < a) (u : a*256^d ≤ q^d) :
    ∃ F : Finset (Finset (PairGrid q d)), GridBundles a F := by
  obtain ⟨F,d',v,g⟩ := maximal_set (GridCluster (q:=q) (d:=d) a) Disjoint (fun _ _ e => e.symm)
  let L := F.biUnion id
  let R := centerGrid q d \ L
  let f (t : Midpoint q d) := R.filter (fun p => midpointOf p = t)
  have cap (t) : (f t).card ≤ a*16^d := by
    by_contra! c
    have e : ∀ p ∈ f t, ∀ q ∈ f t, midpointOf p = midpointOf q :=
      fun _ l _ r => (mem_filter.mp l).2.trans (mem_filter.mp r).2.symm
    obtain ⟨A,b,w,k⟩ := extract_grid e c
    have s : A ⊆ R := b.trans (filter_subset _ _)
    have cl : GridCluster a A :=
      ⟨w,s.trans sdiff_subset,fun p i q l => e p (b i) q (b l),k⟩
    have dis B (b : B ∈ F) : Disjoint A B :=
      disjoint_left.mpr fun p i l => (mem_sdiff.mp (s i)).2 (mem_biUnion.mpr ⟨B,b,l⟩)
    obtain ⟨p,y⟩ := card_pos.mp (show 0 < A.card by omega)
    exact disjoint_left.mp (dis _ (g _ cl dis)) y y
  have rest : 4*R.card ≤ Fintype.card (Grid q d)^2 := by
    have sub : R ⊆ univ.biUnion f := fun p l =>
      mem_biUnion.mpr ⟨midpointOf p,mem_univ _,mem_filter.mpr ⟨l,rfl⟩⟩
    have t := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => cap i)))
    have e : Fintype.card (Midpoint q d) = (2*q)^d := by simp [Midpoint]
    rw [sum_const,card_univ,smul_eq_mul,e] at t
    exact (Nat.mul_le_mul_left _ t).trans (grid_waste (by have := NeZero.pos q; exact le_trans (show 0 < 2*q^4 by positivity) h) u)

  have sz : L.card = F.card*a := by
    unfold L
    rw [card_biUnion (t:=id) v]
    simp only [id]
    rw [sum_congr rfl (g:=fun _ => a) (fun A i => (d' A i).size),
      sum_const,smul_eq_mul]
  refine ⟨F,d',v,?_,?_⟩
  · have sub : L ⊆ centerGrid q d := by
      intro p r
      obtain ⟨A,i,b⟩ := mem_biUnion.mp r
      exact (d' A i).center b
    have e : R.card + L.card = (centerGrid q d).card := card_sdiff_add_card_eq_card sub
    rw [mul_assoc,← sz]
    have := grid_many h
    omega
  have t := card_le_univ L
  rw [sz,show Fintype.card (PairGrid q d) = Fintype.card (Grid q d)^2 from
    by rw [sq,Fintype.card_prod]] at t
  exact t

end

/-! ### Grid Dense -/

section
variable {q d a b : ℕ}
variable {p z : PairGrid q d} {E A B : Finset (PairGrid q d)}


theorem from_grid {F : Finset (Finset (PairGrid q d))}
    {I : Type} [Fintype I] (w : GridBundles (Fintype.card I) F) :
    Nonempty (Batches F I (Grid q d)) := by
  let e : ∀ m : F, I ≃ (m.val : Type) := fun m => Fintype.equivOfCardEq
    (by rw [Fintype.card_coe]; exact (w.cluster _ m.property).size.symm)
  let f := fun (m : F) (i : I) => (e m i).val
  have t (m : F) (i : I) : f m i ∈ m.val := (e m i).property
  have y (m : F) (i l : I) :
      midpointOf (f m i) = midpointOf (f m l) :=
    (w.cluster _ m.property).same _ (t m i) _ (t m l)
  let p : F → Fin 2 → I ↪ Grid q d := fun m s =>
    ⟨fun i => if s = 0 then (f m i).1 else (f m i).2,by
      intro i l r
      apply (e m).injective
      apply Subtype.ext
      apply midpoint_inj (y m i l)
      split at r
      · exact Or.inl r
      exact Or.inr r⟩
  refine ⟨p,?_⟩
  intro m n i l r
  have r0 : (f m i).1 = (f n (l 0)).1 := r 0
  have r1 : (f m i).2 = (f n (l 1)).2 := r 1

  have dc (m : F) (i) : typical (f m i) :=
    (mem_filter.mp ((w.cluster _ m.property).center (t m i))).2
  have a : f n (l 0) = f n (l 1) := by
    by_contra u
    have g : 2*d < distanceSq (f n (l 0)).1 (f n (l 1)).1 :=
      (w.cluster _ n.property).gap (t n _) (t n _) u
    have v := (dc m i).1
    rw [r0,r1] at v
    have b := (dc n (l 0)).2
    have b' := (dc n (l 1)).2
    have c := midpoint_cross (y n (l 0) (l 1))
    have g' : 2*(d:ℝ) < (distanceSq (f n (l 0)).1 (f n (l 1)).1 : ℝ) := by exact_mod_cast g
    linarith only [v,b,b',c,g']
  have r' : f m i = f n (l 0) := Prod.ext r0 (by rw [r1,a])
  apply Subtype.ext
  by_contra u
  exact disjoint_left.mp (w.disj m.property n.property u)
    (t m i) (by rw [r'];exact t _ _)

theorem grid_batches [NeZero q] {I : Type} [Fintype I] [Nonempty I] (h : 2*q^4 ≤ d)
    (u : Fintype.card I * 256^d ≤ q^d) :
    ∃ (M : Type) (_ : Fintype M), Nonempty (Batches M I (Grid q d)) ∧
      Fintype.card (Grid q d)^2 ≤ 4*Fintype.card M*Fintype.card I ∧
      Fintype.card M * Fintype.card I ≤ Fintype.card (Grid q d)^2 := by
  obtain ⟨F,w⟩ := grid_packed h (Fintype.card_pos (α:=I)) u
  refine ⟨F,inferInstance,from_grid w,?_⟩
  rw [Fintype.card_coe]
  exact ⟨w.many,w.few⟩

end

end MonotoneClique

#print axioms MonotoneClique.maximal_set
#print axioms MonotoneClique.distance_sym
#print axioms MonotoneClique.offset_cast
#print axioms MonotoneClique.geom_axis
#print axioms MonotoneClique.offset_sum
#print axioms MonotoneClique.grid_ball
#print axioms MonotoneClique.midpoint_eq
#print axioms MonotoneClique.midpoint_inj
#print axioms MonotoneClique.midpoint_cross
#print axioms MonotoneClique.centered_grid
#print axioms MonotoneClique.grid_deviations
#print axioms MonotoneClique.distance_deviation
#print axioms MonotoneClique.grid_many
#print axioms MonotoneClique.extract_grid
#print axioms MonotoneClique.grid_waste
#print axioms MonotoneClique.grid_packed
#print axioms MonotoneClique.from_grid
#print axioms MonotoneClique.grid_batches
