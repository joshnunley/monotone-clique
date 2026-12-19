import Conditioning

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Difficult -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}

def Difficult (x : X → Bit V) (w : ℕ) (U : Finset V) (F : Family V) :=
  rho (3*w) < prob (fun i : SectionAt x U => ¬seen F (x i.val))

variable (o : Orthogonal (band V (64*(2*k))) (signs x))
    (a : U.card < k) (l : Short k F) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (r : 2^32*w ≤ R)

include o a l g u m r in
theorem Difficult.tighten (p : Difficult x w U F) (n : B.Nonempty)
    (h : ∀ j ∈ B, seen F (y j)) :
    ∃ S : Finset V, Disjoint S U ∧ 0 < S.card ∧ S.card ≤ k ∧
      B.card < R^S.card * (B.filter fun j => holds (y j) S).card := by
  let Z j := pick F (y j) \ U
  have t (j : Y) : (Z j).card ≤ k := (card_le_card sdiff_subset).trans (l.picked _)
  have e : Nonempty (SectionAt x U) := by
    obtain ⟨i,v⟩ := covers_of_orthogonal o U (by omega)
    exact ⟨i,v⟩
  have v : ¬Spread R B Z := by
    intro z
    have c := log_sample (resample_orth o
      (show U.card + 64*k ≤ 64*(2*k) by omega)) z n (fun j _ => t j) g u m r
    apply p.not_ge
    refine le_trans ?_ c
    rw [avg_pair]
    apply avg_mono
    intro i
    apply avg_lower
    intro b
    apply flag_mono
    rintro no ⟨j,jB,L⟩
    exact no ⟨_,pick_mem (h j jB), fun i' m' => by
      by_cases e : i' ∈ U
      · exact i.property _ e
      simpa [resample,e] using L i' (mem_sdiff.mpr ⟨m',e⟩)⟩
  unfold Spread at v
  push Not at v
  obtain ⟨S,q⟩ := v
  have b : 0 < (B.filter fun j => S ⊆ Z j).card := Nat.pos_of_ne_zero (by
    intro e
    rw [e,mul_zero] at q
    omega)
  obtain ⟨j,c⟩ := card_pos.mp b
  have i := (mem_filter.mp c).2
  refine ⟨S,Disjoint.mono_left i sdiff_disjoint,?_,(card_le_card i).trans (t j),
    q.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  · by_contra! f
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero f)] at q
    simp at q
  intro j jB
  obtain ⟨e,f⟩ := mem_filter.mp jB
  exact mem_filter.mpr ⟨e,(pick_held F (y j)).sub (Subset.trans f sdiff_subset)⟩

end

/-! ### Trace -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] [LinearOrder E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}

def problems (x : X → Bit V) (w : ℕ) (scope : E → Finset W) (C : E → Family V)
    (U : Finset V) (J : Finset W) :=
  univ.filter fun e => scope e ⊆ J ∧ Difficult x w U (C e)

def priority (x : X → Bit V) (w : ℕ) (scope : E → Finset W) (C : E → Family V)
    (U : Finset V) (J : Finset W) : Option E :=
  let A := problems x w scope C U J
  if h : A.Nonempty then some (A.min' h) else none

omit [Fintype V] [Nonempty X] in
theorem next_edge (i : (problems x w scope C U J).Nonempty) :
    ∃ e, priority x w scope C U J = some e ∧ scope e ⊆ J ∧ Difficult x w U (C e) :=
  ⟨_,by simp only [priority,dif_pos i],(mem_filter.mp (min'_mem _ i)).2⟩

omit [Fintype V] [Nonempty X] in
theorem priority_recovers (a : priority x w scope C U J = some e)
    (b : scope e ⊆ T) (c : T ⊆ J) : priority x w scope C U T = some e := by
  simp only [priority] at a ⊢
  split at a
  next h =>
    have r := Option.some.inj a
    subst e
    have q := (mem_filter.mp (min'_mem _ h)).2.2
    have u : (problems x w scope C U J).min' h ∈ problems x w scope C U T :=
      mem_filter.mpr ⟨mem_univ _,b,q⟩
    rw [dif_pos (show (problems x w scope C U T).Nonempty from ⟨_,u⟩)]
    congr 1
    apply le_antisymm (min'_le _ _ u)
    apply le_min'
    intro v m
    obtain ⟨n,d,l⟩ := mem_filter.mp m
    exact min'_le _ _ (mem_filter.mpr ⟨n,Subset.trans d c,l⟩)
  contradiction

def TraceSet (d k : ℕ) (H : Y → Finset W) (B : Finset Y) (J : Finset W)
    (A : Finset (Finset W)) : Prop :=
  ∀ j ∈ B, ∀ T, J ⊆ T → T ⊆ H j → T.card ≤ d*k → T ∈ A

end

/-! ### Trace Mass -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] [LinearOrder E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}

def fee (D R k b u : ℕ) := 2 * R^k * D^u * b

omit [Fintype V] in
theorem leaf_weight (h : D ≤ R) (q : Sparse R (2*k) y)
    (b : 0 < k) (l : k ≤ U.card) (a : U.card ≤ 2*k)
    (g : ∀ j ∈ B, holds (y j) U) :
    fee D R k B.card U.card ≤ D^k * Fintype.card Y := by
  have p := q U a
  rw [avg,count_flags,← mul_div_assoc] at p
  have u : 3 * rho (24*U.card) ≤ 1/2 := by
    have i := rho_antitone (show 3 ≤ 24*U.card by omega)
    have j : rho 3 = 1/8 := by norm_num [rho]
    linarith
  have v := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Y)).mp (p.trans u)
  have c : B ⊆ univ.filter fun j => holds (y j) U :=
    fun j m => mem_filter.mpr ⟨mem_univ _,g j m⟩
  have z : 2*R^U.card*B.card ≤ Fintype.card Y := by
    refine (Nat.mul_le_mul_left _ (card_le_card c)).trans ?_
    rw [mul_assoc]
    have m := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 2 by norm_num)
    rw [← mul_assoc 2 (1/2:ℝ),show (2:ℝ)*(1/2)=1 by norm_num,one_mul] at m
    exact_mod_cast m
  have e : 2*R^k*D^U.card ≤ D^k*(2*R^U.card) := by
    conv => lhs; rhs; rw [← Nat.add_sub_of_le l,pow_add]
    conv => rhs; rhs; rhs; rw [← Nat.add_sub_of_le l,pow_add]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h (U.card-k)))) ?_
    exact le_of_eq (by ring)
  unfold fee
  refine (Nat.mul_le_mul_right _ e).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ z

theorem fee_step {b i c u : ℕ} (w : b ≤ D^i * c) :
    fee D R k b u ≤ fee D R k c (u+i) := by
  unfold fee
  rw [pow_add,← mul_assoc, mul_assoc _ (D^i)]
  exact Nat.mul_le_mul_left _ w

omit [Fintype Y] [Nonempty Y] in
theorem fee_split {I : Type} [Fintype I] [DecidableEq I] (f : Y → I) (B : Finset Y) (D R k u : ℕ) :
    fee D R k B.card u = ∑ i, fee D R k (B.filter fun j => f j = i).card u := by
  unfold fee
  rw [← mul_sum,← card_eq_sum_card_fiberwise (f:=f) (t:=univ)
    (s:=B) (fun j _ => mem_univ _)]

end

/-! ### Trace Induction -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] [LinearOrder E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}

set_option maxHeartbeats 800000 in
theorem trace_induction {B : Finset Y} {U : Finset V} {J : Finset W} {A : Finset (Finset W)}
    (p : Test x y R k) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (a : 2^32*w ≤ D) (b : D ≤ R) (width : ∀ e, Short k (C e))
    (locality : ∀ e, (scope e).card ≤ d)
    (yes : ∀ j ∈ B, ∀ e, scope e ⊆ H j → seen (C e) (y j))
    (no : ∀ j ∈ B, ∀ S : Finset V, S.card < k → (problems x w scope C S (H j)).Nonempty)
    (codes : TraceSet d k H B J A)
    (limit : U.card ≤ 2*k) (know : ∀ j ∈ B, holds (y j) U)
    (loc : J.card ≤ d*U.card) (cap : J.card ≤ d*k) (sub : ∀ j ∈ B, J ⊆ H j) :
    fee D R k B.card U.card ≤ D^k * Fintype.card Y * A.card := by
  have kp := p.pos
  by_cases t : k ≤ U.card
  · by_cases n : B.Nonempty
    · obtain ⟨j,h⟩ := n
      have e := codes j h J Subset.rfl (sub j h) cap
      exact (leaf_weight b p.spread (by omega) t limit know).trans
        (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,e⟩))
    simp [fee,not_nonempty_iff_eq_empty.mp n]
  let f := priority x w scope C U
  let v (j : Y) := f (H j)
  rw [fee_split v B,card_eq_sum_card_fiberwise (f:=f) (t:=univ)
    (s:=A) (fun _ _ => mem_univ _),mul_sum]
  apply sum_le_sum
  intro i _
  let B' := B.filter fun j => v j = i
  by_cases n : B'.Nonempty
  case neg =>
    change fee D R k B'.card U.card ≤ _
    simp [fee,not_nonempty_iff_eq_empty.mp n]
  obtain ⟨j,sj⟩ := n
  obtain ⟨jB,r⟩ := mem_filter.mp sj
  obtain ⟨e,eq,_,h⟩ := next_edge (no j jB U (by omega))
  have id : i = some e := r.symm.trans eq
  have current (j : Y) (s : j ∈ B') : scope e ⊆ H j := by
    obtain ⟨jB,t⟩ := mem_filter.mp s
    obtain ⟨e',l,d',_⟩ := next_edge (no j jB U (by omega))
    have z := Option.some.inj (l.symm.trans (t.trans id))
    exact z ▸ d'
  obtain ⟨S,ds,yS,sk,vS⟩ := h.tighten p.orth (by omega) (width e) g u m a
    (show B'.Nonempty from ⟨_,sj⟩) (fun i q => yes i (mem_filter.mp q).1 _ (current i q))
  let B'' := B'.filter fun j => holds (y j) S
  have incl : B'' ⊆ B' := filter_subset _ _
  have base : B'' ⊆ B := Subset.trans incl (filter_subset _ _)
  have inc : (U ∪ S).card = U.card + S.card := card_union_of_disjoint ds.symm
  have size : (J ∪ scope e).card ≤ d*(U.card+1) := by
    rw [mul_add,mul_one]
    exact (card_union_le _ _).trans (Nat.add_le_add loc (locality _))
  refine (fee_step vS.le).trans ?_
  rw [← inc]
  refine trace_induction (B:=B'') (J:=J ∪ scope e) (U:=U ∪ S) p g u m a b width locality
    (fun j s => yes j (base s)) (fun j s => no j (base s)) ?_ (by omega) ?_ ?_ ?_ ?_
  · intro j q T l r t
    have z := (mem_filter.mp (incl q)).2
    have recov := priority_recovers (z.trans id) (Subset.trans subset_union_right l) r
    exact mem_filter.mpr ⟨codes _ (base q) _ (Subset.trans subset_union_left l) r t,recov.trans id.symm⟩
  · intro j q z h
    exact (mem_union.mp h).elim (know j (base q) z) ((mem_filter.mp q).2 z)
  · exact size.trans (Nat.mul_le_mul_left _ (by omega))
  · exact size.trans (Nat.mul_le_mul_left _ (by omega))
  exact fun j q => union_subset (sub j (base q)) (current j (incl q))
termination_by k - U.card
decreasing_by omega

end

/-! ### Trace Bound -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]

theorem trace_bound (p : Test x y R k) (g : 0 < w) (u : w ≤ k) (m : k < 2^w)
    (width : ∀ e, Short k (C e)) (locality : ∀ e, (scope e).card ≤ d)
    (yes : ∀ j ∈ B, ∀ e, scope e ⊆ H j → seen (C e) (y j))
    (no : ∀ j ∈ B, ∀ S : Finset V, S.card < k → (problems x w scope C S (H j)).Nonempty)
    (large : Fintype.card Y ≤ 2*B.card) :
    R^k ≤ (2^32*w)^k * (band W (d*k)).card := by
  let _ : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have a : 2^32*w ≤ R := by have := p.large; omega
  have l := trace_induction (U:=∅) (J:=∅) (A:=band W (d*k)) p g u m le_rfl a width
    locality yes no (fun _ _ _ _ _ h => mem_band.mpr h)
      (by simp) (by simp [holds]) (by simp) (by simp) (by simp)
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Y))
  unfold fee at l
  rw [card_empty,pow_zero,mul_one] at l
  rw [mul_left_comm,← mul_assoc]
  refine le_trans ?_ l
  rw [mul_comm _ (R^k),mul_comm 2 (R^k),mul_assoc]
  exact Nat.mul_le_mul_left _ large

theorem scope_limit
    (h : R^k ≤ D^k * (band W (d*k)).card) (pos : 0 < k) :
    (d*k)^d * R ≤ D * (4*(Fintype.card W+d*k))^d := by
  have a := (Nat.mul_le_mul_left ((d*k)^(d*k)) h).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (band_choose W (d*k))))
  rw [mul_left_comm _ (D^k)] at a
  have e := a.trans (Nat.mul_le_mul_left _ (entropy_bound (Fintype.card W+d*k) (d*k)))
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow] at e
  exact (Nat.pow_le_pow_iff_left pos.ne').mp e

theorem half_mass (P : Bit Y) (h : prob P ≤ 1/2) :
    Fintype.card Y ≤ 2*(univ.filter fun j => ¬P j).card := by
  have a : 1 ≤ prob P + prob (fun j => ¬P j) := by
    rw [prob,prob,← avg_add]
    exact avg_lower (fun j => by by_cases l : P j <;> simp [l])
  have u : 1/2 ≤ prob (fun j => ¬P j) := by linarith
  rw [prob,avg,count_flags,le_div_iff₀ (by positivity)] at u
  have b := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 2 by norm_num)
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul] at b
  norm_cast at b
  refine b.trans (le_of_eq ?_)
  congr 2
  ext
  simp

end

/-! ### Obstruction -/

section
variable {V W E X Y : Type} [Fintype V] [Fintype X] [Nonempty X]
    {x : X → Bit V} {y : Y → Bit V} {R k d w s : ℕ}
    {F : Family V} {U S : Finset V} {B : Finset Y}
variable [Fintype E] {scope : E → Finset W} {C : E → Family V}
    {J T : Finset W} {e : E}
variable [Fintype Y] [Nonempty Y] {H : Y → Finset W} {A : Finset (Finset W)} {D : ℕ}
variable [Fintype W]

omit [Fintype W] in
theorem find_problem (o : Orthogonal (band V (64*(2*k))) (signs x))
    (p : 2 ≤ k) (g : 0 < w) (small : Fintype.card E ≤ 2^(2*w))
    (a : U.card < k) (N : Bit X) (lost : prob N ≤ rho (2*k))
    (bad : ∀ i, ¬N i → ¬(∀ e, scope e ⊆ J → seen (C e) (x i))) :
    (problems x w scope C U J).Nonempty := by
  have : Nonempty (SectionAt x U) := by
    obtain ⟨i,b⟩ := covers_of_orthogonal o U (by omega)
    exact ⟨i,b⟩
  have l : prob (fun i : SectionAt x U => N i.val) ≤ 1/4 := by
    refine (conditional_loss o (by omega) N).trans
      ((mul_le_mul_of_nonneg_left lost (by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (rho_antitone (show U.card+2 ≤ 2*k by omega))
      (by positivity : 0 ≤ (2:ℝ)^U.card)).trans_eq ?_
    rw [rho_add,← mul_assoc,rho_cancel]
    norm_num [rho]
  by_contra z
  let P (i : SectionAt x U) (e : E) := scope e ⊆ J ∧ ¬seen (C e) (x i.val)
  have t (e : E) (_ : e ∈ univ) : prob (fun i => P i e) ≤ rho (3*w) := by
    by_cases h : scope e ⊆ J
    · have j : ¬Difficult x w U (C e) :=
        fun d => z ⟨e,mem_filter.mpr ⟨mem_univ _,h,d⟩⟩
      exact (avg_mono fun _ => flag_mono And.right).trans (le_of_not_gt j)
    simp only [prob,P,h,false_and,flag_no,not_false_eq_true,avg_const]
    exact (rho_pos _).le
  have f : prob (fun i => ∃ e ∈ univ, P i e) ≤ 1/2 := by
    refine (avg_union _ P).trans ((sum_le_sum t).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    have e : (Fintype.card E : ℝ) ≤ 2^(2*w) := by exact_mod_cast small
    refine (mul_le_mul e (rho_antitone (show 2*w+1 ≤ 3*w by omega)) (rho_pos _).le
      (by positivity)).trans_eq ?_
    rw [rho_add,← mul_assoc,rho_cancel]
    norm_num [rho]
  have h : 1 ≤ prob (fun i : SectionAt x U => N i.val) + prob (fun i => ∃ e ∈ univ, P i e) := by
    rw [prob,prob,← avg_add]
    apply avg_lower
    intro i
    by_cases j : N i.val
    · rw [flag_yes j]
      exact le_add_of_nonneg_right (flag_nn _)
    obtain ⟨e,b,c⟩ := not_forall₂.mp (bad _ j)
    rw [flag_yes (show ∃ e ∈ univ, P i e from ⟨e,mem_univ e,b,c⟩)]
    exact le_add_of_nonneg_left (flag_nn _)
  linarith

end

end MonotoneClique

#print axioms MonotoneClique.Difficult.tighten
#print axioms MonotoneClique.next_edge
#print axioms MonotoneClique.priority_recovers
#print axioms MonotoneClique.leaf_weight
#print axioms MonotoneClique.fee_step
#print axioms MonotoneClique.fee_split
#print axioms MonotoneClique.trace_induction
#print axioms MonotoneClique.trace_bound
#print axioms MonotoneClique.scope_limit
#print axioms MonotoneClique.half_mass
#print axioms MonotoneClique.find_problem
