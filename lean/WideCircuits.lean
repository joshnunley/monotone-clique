import Model
import Scores
import JointWitnesses
import Labels

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Wide Start -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {R k s t : ℕ}
    {A : Set (Bit V → ℝ)} {f : Bit V → ℝ}

def WideApprox (x : X → Bit V) (y : Y → Bit V) (k s : ℕ) (A : Set (Bit V → ℝ)) :=
  ∃ (P : Bit Y) (N : Bit X), prob P ≤ s*rho (4*k) ∧ prob N ≤ s*rho (4*k) ∧
    ∀ f ∈ A, ∃ g, LocalValue k g ∧
      (∀ i, ¬P i → f (y i) ≤ g (y i)) ∧ (∀ i, ¬N i → g (x i) ≤ f (x i) ∧ raised k g (x i) ≤ f (x i))

omit [Fintype V] in
theorem local_input (u : f ∈ inputsReal query) (p : 2 ≤ k) : LocalValue k f := by
  rcases u with ⟨i,rfl⟩|⟨c,rfl⟩
  · refine ⟨fun _ _ h => flag_mono (h i),fun z => ?_⟩
    by_cases a : z i
    · exact ⟨{i},by simp; omega,by simpa [holds] using a,by simp [query,mark,a]⟩
    exact ⟨∅,by simp,by simp [holds],by simp [query,mark,a]⟩
  exact ⟨fun _ _ _ => le_rfl,fun _ => ⟨∅,by simp,by simp [holds],rfl⟩⟩

theorem input_raised (u : f ∈ inputsReal query) (p : 2 ≤ k) (z : Bit V) :
    raised k f z ≤ f z := by
  have e : (∅ : Finset V) ∈ band V k := mem_band.mpr (by simp)
  obtain ⟨S,_,a,w⟩ := attain e (stretch (2^35*k) k f) z
  rw [raised,← w]
  obtain ⟨I,A,W,n,b,_,d⟩ := stretch_witness (2^35*k) k f S
  have h (i : V) : ∃ j ∈ A, i ∉ W j := by
    by_contra! q
    have m := b {i}
    rw [filter_true_of_mem (fun j r => singleton_subset_iff.mpr (q j r)),
      card_singleton,pow_one] at m
    have r := Nat.le_of_mul_le_mul_right (m.trans_eq (one_mul _).symm) (card_pos.mpr n)
    omega
  rcases u with ⟨i,rfl⟩|⟨c,rfl⟩
  · obtain ⟨j,m,u⟩ := h i
    obtain ⟨T,v,w⟩ := d j m
    exact (mem_filter.mp v).2.trans (flag_mono (fun t =>
      a i ((mem_union.mp (w t)).resolve_right u)))
  obtain ⟨j,m⟩ := n
  obtain ⟨_,v,_⟩ := d j m
  exact (mem_filter.mp v).2

theorem Test.wide_start (p : Test x y R k) : WideApprox x y k 0 (inputsReal query) := by
  refine ⟨fun _ => False,fun _ => False,by simp [prob,avg],by simp [prob,avg],?_⟩
  exact fun f e => ⟨f,local_input e p.pos,fun _ _ => le_rfl,fun _ _ => ⟨le_rfl,input_raised e p.pos _⟩⟩

end

/-! ### Wide Step -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {R k s t : ℕ}
    {A : Set (Bit V → ℝ)} {f : Bit V → ℝ}

omit [Fintype V] in
theorem union_rate {P Q : X → Prop} (p : 0 < k) (a : prob P ≤ rho (20*k))
    (b : prob Q ≤ rho (20*k)) : prob (fun i => P i ∨ Q i) ≤ rho (4*k) := by
  refine (avg_mono (fun _ => flag_or _ _)).trans ?_
  rw [avg_add]
  have h := rho_antitone (show 4*k+1 ≤ 20*k by omega)
  rw [rho_add,show rho 1 = 1/2 by norm_num [rho]] at h
  exact (add_le_add a b).trans (by linarith)

variable [Nonempty X] [Nonempty Y]

theorem WideApprox.step {E : Type} [Fintype E] {u : E → Bit V → ℝ} {h : (E → ℝ) → ℝ}
    (p : Test x y R k) (d : 2^35*(k+t) ≤ R) (a : WideApprox x y k s A)
    (b : Fintype.card E ≤ t) (q : ∀ i, u i ∈ A) (m : Monotone h) :
    WideApprox x y k (s+1) (insert (fun z => h (fun i => u i z)) A) := by
  obtain ⟨P,N,v,w,r⟩ := a
  choose g l c e using fun i => r _ (q i)
  let α (S : Finset V) := h (fun i => stretch (2^35*k) k (g i) S)
  let G := peak (band V k) α
  have y0 : (∅ : Finset V) ∈ band V k := mem_band.mpr (by simp)
  have z : LocalValue k G := peak_local y0 _ (fun _ t => mem_band.mp t)
  obtain ⟨j,g0,up,cost,ext⟩ := p.small_image z
  have nb := union_rate (lt_of_lt_of_le (by decide) p.pos) cost ext
  have pb := overflow (J:=univ) p.spread l (by have := p.pos; omega)
    (by rw [card_univ]; omega)
  refine ⟨_,_,add_exception v pb,add_exception w nb,?_⟩
  intro f a
  rcases Set.mem_insert_iff.mp a with rfl|a
  · refine ⟨j,g0,fun i l => ?_,fun i l => ?_⟩
    · obtain ⟨iP,t⟩ := not_or.mp l
      unfold depleted at t
      push Not at t
      obtain ⟨S,_,s,d,iS⟩ := t
      refine le_trans ?_ ((peak_le y0 α (mem_band.mpr s.le) d).trans (up _))
      exact m (fun e => (c e _ iP).trans (iS e (mem_univ _)))
    obtain ⟨iN,t⟩ := not_or.mp l
    obtain ⟨c1,c2⟩ := not_or.mp t
    obtain ⟨S,s,d,v⟩ := attain y0 α (x i)
    have u1 : j (x i) ≤ h (fun e => u e (x i)) :=
      (le_of_not_gt c1).trans (v.symm.trans_le (m (fun l =>
        (peak_le y0 _ s d).trans (e l _ iN).2)))
    exact ⟨u1,(le_of_not_gt c2).trans u1⟩
  obtain ⟨f',l,c,e⟩ := r _ a
  exact ⟨f',l,fun i t => c i (not_or.mp t).1,fun i t => e i (not_or.mp t).1⟩

theorem WideRun.approx (p : Test x y R k) (d : 2^35*(k+t) ≤ R)
    (h : WideRun t (inputsReal query) A s) : WideApprox x y k s A := by
  induction h with
  | start => exact p.wide_start
  | combine _ b q m ih => exact ih.step p d b q m

end

/-! ### Wide Gap -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    {x : X → Bit V} {y : Y → Bit V} {R k s t : ℕ}
    {A : Set (Bit V → ℝ)} {f g : Bit V → ℝ}

theorem LocalValue.cut (l : LocalValue k f) (a : ℝ) :
    ∃ F, Short k F ∧ ∀ z, seen F z ↔ a ≤ f z := by
  refine ⟨above (band V k) (fun S => f (mark S)) a,
    fun _ h => mem_band.mp (mem_filter.mp h).1,fun z => ?_⟩
  constructor
  · rintro ⟨S,s,t⟩
    exact (mem_filter.mp s).2.trans (l.1 t)
  intro h
  obtain ⟨S,s,u,e⟩ := l.2 z
  exact ⟨S,mem_filter.mpr ⟨mem_band.mpr s,h.trans_eq e.symm⟩,u⟩

variable [Nonempty X] [Nonempty Y] {f : Bit (Bit V)}

theorem Test.wide_gap (p : Test x y R k) (d : 2^35*(k+t) ≤ R) (h : WideCircuit query f s t) (hs : s ≤ 2^k) :
    prob (fun v => f (y v)) - prob (fun v => f (x v)) ≤ 1/8 := by
  obtain ⟨_,a,run,ha,g,mem,t,eq⟩ := h
  obtain ⟨P,N,hP,hN,u⟩ := run.approx p d
  obtain ⟨z,l,b,c⟩ := u g mem
  obtain ⟨F,w,e⟩ := l.cut t
  have l (v) (h : ¬P v) (d : f (y v)) : seen F (y v) :=
    (e _).mpr (((eq _).mp d).trans (b v h))
  have r (v) (h : ¬N v) (d : seen F (x v)) : f (x v) :=
    (eq _).mpr (((e _).mp d).trans (c v h).1)
  have pP : prob P ≤ 1/64 := hP.trans (cost_bound (ha.trans hs) p.pos)
  have pN : prob N ≤ 1/64 := hN.trans (cost_bound (ha.trans hs) p.pos)
  have L := prob_bound l
  have M := prob_bound r
  by_cases large : 1/16 ≤ prob (fun v => seen F (y v))
  · have lo := (p.output w large).trans
      (rho_antitone (show 6 ≤ 20*(2*k) by have := p.pos; omega))
    have hi : prob (fun v => f (y v)) ≤ 1 := avg_upper fun _ => flag_le _
    have a : 1 ≤ prob (fun v => seen F (x v)) + prob (fun v => ¬seen F (x v)) := by
      unfold prob
      rw [← avg_add]
      apply avg_lower
      intro v
      by_cases e : seen F (x v) <;> simp [e]
    have b : rho 6 = 1/64 := by norm_num [rho]
    linarith
  have q : 0 ≤ prob (fun v => f (x v)) := avg_nn fun _ => flag_nn _
  linarith

theorem Test.wide_hard (p : Test x y R k) (d : 2^35*(k+t) ≤ R) (u : ∀ v, f (y v)) (w : ∀ v, ¬f (x v))
    (h : WideCoins query f s t) : 2^k < s := by
  by_contra! hs
  obtain ⟨K,i,c,z,hz,g⟩ := h
  have hi := c.le fun j => p.wide_gap d (hz j) hs
  unfold prob at hi
  rw [c.sub,c.avg,c.avg,c.const] at hi
  have hp := avg_lower fun v => (g (y v)).1 (u v)
  have hn := avg_upper fun v => (g (x v)).2 (w v)
  linarith

end

/-! ### Test Scale -/

section
variable {I J D B X : Type} [Fintype I] [Fintype J] [Fintype D] [Nonempty D]
    [AddCommGroup B] [Fintype B] {A : D → I × J → B} {k l : ℕ}


variable [Nonempty J] [Fintype X] [Nonempty X]

theorem AlmostFree.test_at {R : ℕ} (bnd : 2^36*k ≤ R) (opts : R * 2^24 ≤ Fintype.card J) (a : AlmostFree A (Fintype.card I)) (scale : Scale I J B k)
    (p : Parity B X) :
    ∃ d b, ∃ (Y Z : Type) (_ : Fintype Y) (_ : Fintype Z)
      (_ : Nonempty Y) (_ : Nonempty Z) (x : Z → Bit (I × J)) (y : Y → Bit (I × J)),
      Test x y R k ∧ (∀ j, Feasible (A d) b (y j)) ∧
      (∀ i, ¬ Generated (A d) b (x i)) := by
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
  have z : Test x y R k := by
    refine ⟨sparse_bucket u opts,p.orth v,scale.pos,by omega⟩
  refine ⟨s.1,s.2,_,_,_,_,has_bucket u,p.rejects (target_ne v),x,y,z,fun j => ⟨j.val,fun _ => rfl,j.property⟩,?_⟩
  rintro r ⟨S,g,m⟩
  have f := p.sum S (A s.1) r.val
  change p.val (∑ i ∈ S, A s.1 i) r.val = _ at f
  rw [← codeSum,m,r.property,prod_eq_one (fun _ e => g _ e)] at f
  norm_num at f

end

end MonotoneClique

#print axioms MonotoneClique.local_input
#print axioms MonotoneClique.input_raised
#print axioms MonotoneClique.Test.wide_start
#print axioms MonotoneClique.union_rate
#print axioms MonotoneClique.WideApprox.step
#print axioms MonotoneClique.WideRun.approx
#print axioms MonotoneClique.LocalValue.cut
#print axioms MonotoneClique.Test.wide_gap
#print axioms MonotoneClique.Test.wide_hard
#print axioms MonotoneClique.AlmostFree.test_at
