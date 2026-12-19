import DirectSum
import MixedModel

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Program Tree -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {P L H : Bit X} {b n w : ℕ} {D : Set (X → ℝ)} {r : X → ℕ}

/-- Adaptive computation. Numbers are upper bounds on the cost of every
path, in order ordinary and special gates together, special wires, branches.
At a branch both subprograms keep all current real signals. -/
inductive Program {X : Type} (t : ℕ) :
    Set (X → ℝ) → Bit X → ℕ → ℕ → ℕ → Prop where
  | output {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} :
      tells A f → Program t A f s m d
  | real {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} {E : Type} [Fintype E]
      {g : E → X → ℝ} {h : (E → ℝ) → ℝ} :
      Fintype.card E ≤ t → (∀ i, g i ∈ A) → Monotone h →
      Program t (insert (fun x => h (fun i => g i x)) A) f s m d →
      Program t A f (s+1) m d
  | special {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} {E : Type} [Fintype E]
      {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} :
      (∀ i, g i ∈ A) → Monotone h →
      Program t (insert (booleanGate g q h) A) f s m d →
      Program t A f (s+1) (m+Fintype.card E) d
  | branch {A : Set (X → ℝ)} {p f g : Bit X} {s m d : ℕ} :
      tells A p → Program t A f s m d → Program t A g s m d →
      Program t A (fun x => if p x then g x else f x) s m (d+1)

def Adaptive (v : I → Bit X) (f : Bit X) (s t m d : ℕ) :=
  Program t (inputsReal v) f s m d

def AdaptiveCoins (v : I → Bit X) (f : Bit X) (s t m d : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (b : K → Bit X),
    (∀ k, Adaptive v (b k) s t m d) ∧ Good c b f

theorem AdaptiveCoins.exact (a : Adaptive v f s t m d) : AdaptiveCoins v f s t m d := by
  let b : Coin Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  refine ⟨Unit,inferInstance,b,fun _ => f,fun _ => a,?_⟩
  intro x
  rw [Coin.const]
  constructor
  · intro hx; rw [flag_yes hx]; norm_num
  · intro hx; rw [flag_no hx]; norm_num

theorem Mixed.respects (a : Mixed v t A s m c) (f : X → ℝ) (h : f ∈ A)
    (x y : X) (e : extendsInput v x y) : f x ≤ f y := by
  induction a generalizing f with
  | start =>
    rcases h with ⟨i,rfl⟩|⟨b,rfl⟩
    · exact flag_mono (e i)
    exact le_rfl
  | real _ _ j r ih =>
    rcases h with rfl|h
    · exact r (fun i => ih _ (j i))
    exact ih _ h
  | special _ j r ih =>
    rcases h with rfl|h
    · exact flag_mono (r (fun i u => le_trans u (ih _ (j i))))
    exact ih _ h

end

/-! ### Branch Values -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {P L H : Bit X} {b n w : ℕ} {D : Set (X → ℝ)} {r : X → ℕ}

def fromSet (v : I → Bit X) (t : ℕ) (A : Set (X → ℝ)) (f : Bit X) (n w : ℕ) :=
  ∃ B s m c, Mixed v t B s m c ∧ s ≤ n ∧ m ≤ w ∧ A ⊆ B ∧ tells B f

theorem fromSet.weaken {l z : ℕ} (u : fromSet v t A f n w) (e : B ⊆ A)
    (a : n ≤ l) (b : w ≤ z) : fromSet v t B f l z := by
  obtain ⟨_,_,_,_,p,r,q,d,g⟩ := u
  exact ⟨_,_,_,_,p,r.trans a,q.trans b,e.trans d,g⟩

def joinGate (b : Bool) (p q : Prop) := if b then p ∧ q else p ∨ q

theorem joinGate_mono (b : Bool) {p q p' q' : Prop} (h : p → p') (l : q → q') :
    joinGate b p q → joinGate b p' q' := by
  cases b
  · exact Or.imp h l
  exact And.imp h l

theorem fromSet.join (u : fromSet v t A f n w) (l : 2 ≤ t) (p : tells A P) (b : Bool) :
    fromSet v t A (fun z => joinGate b (P z) (f z)) (n+1) w := by
  obtain ⟨B,s,m,c,h,r,q,d,g,t0,a,e⟩ := u
  obtain ⟨G,v0,a',e'⟩ := p
  let z : Bool → X → ℝ := fun i => if i then G else g
  let F (x : Bool → ℝ) := flag (joinGate b (a' ≤ x true) (a ≤ x false))
  have k : Monotone F := fun _ _ h =>
    flag_mono (joinGate_mono b (fun r => le_trans r (h true)) (fun r => le_trans r (h false)))
  have y (i) : z i ∈ B := by cases i; exact t0; exact d v0
  refine ⟨_,_,_,_,h.real (by simpa using l : Fintype.card Bool ≤ t) y k,by omega,q,
    d.trans (Set.subset_insert _ _),_,Set.mem_insert _ _,1,fun x => ?_⟩
  change joinGate b (P x) (f x) ↔ _
  rw [e' x,e x]
  change _ ↔ (1:ℝ) ≤ flag (joinGate b (a' ≤ G x) (a ≤ g x))
  by_cases w : joinGate b (a' ≤ G x) (a ≤ g x) <;> simp [w]

def arranged (v : I → Bit X) (t : ℕ) (A : Set (X → ℝ)) (f : Bit X) (n w d : ℕ) :=
  ∃ r : X → ℕ, (∀ a, r a < 2^d) ∧ (∀ a b, extendsInput v a b → r a ≤ r b) ∧
    ∀ i, i < 2^d → fromSet v t A (rankCut r f i) n w

theorem arranged.weaken {l z : ℕ} (u : arranged v t A f n w d) (e : B ⊆ A)
    (a : n ≤ l) (b : w ≤ z) : arranged v t B f l z d := by
  obtain ⟨r,g,p,t⟩ := u
  exact ⟨_,g,p,fun i s => (t i s).weaken e a b⟩

end

/-! ### Branch Merge -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {P L H : Bit X} {b n w : ℕ} {D : Set (X → ℝ)} {r : X → ℕ}

theorem arranged.combine (u : arranged v t A L n w d) (g : arranged v t A H n w d)
    (l : 2 ≤ t) (p : tells A P) (r : ∀ a b, extendsInput v a b → P a → P b) :
    arranged v t A (fun a => if P a then H a else L a) (n+1) w (d+1) := by
  obtain ⟨f,s,o,h⟩ := u
  obtain ⟨j,b,q,x⟩ := g
  let m (a) := if P a then 2^d+j a else f a
  let z (a) := if P a then H a else L a
  refine ⟨m,fun a => ?_,fun a c e => ?_,fun i a => ?_⟩
  · rw [pow_succ]
    have := b a
    have := s a
    unfold m
    split <;> omega
  · have := s a
    specialize o a c e
    specialize q a c e
    specialize r a c e
    unfold m
    by_cases t : P a
    · simp [t,r t,q]
    by_cases u : P c <;> simp [t,u,o]
    omega
  change fromSet v t A (rankCut m z i) _ _
  rw [pow_succ] at a
  by_cases y : i < 2^d
  · have e : rankCut m z i = fun v => joinGate false (P v) (rankCut f L i v) := by
      ext v
      by_cases b : P v
      · simp [rankCut,m,z,b,joinGate,show i < 2^d+j v by omega]
      simp [rankCut,m,z,b,joinGate]
    rw [e]
    exact (h _ y).join l p false
  have e : rankCut m z i = fun v => joinGate true (P v) (rankCut j H (i-2^d) v) := by
    ext v
    have a1 := s v
    by_cases b : P v
    · simp only [rankCut,m,z,b,if_true,joinGate,true_and]
      rw [show i < 2^d + j v ↔ i-2^d < j v by omega,
        show i = 2^d + j v ↔ i-2^d = j v by omega]
    simp [rankCut,m,z,b,joinGate,show ¬i < f v by omega,show i ≠ f v by omega]
  rw [e]
  exact (x _ (by omega)).join l p true

end

/-! ### Adaptive Rank -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {P L H : Bit X} {b n w : ℕ} {D : Set (X → ℝ)} {r : X → ℕ}

theorem Mixed.sources (z : Mixed v t A s m c) : inputsReal v ⊆ A := by
  induction z with
  | start => exact Set.Subset.rfl
  | real _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | special _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Program.arrange (l : 2 ≤ t) (z : Program t A f s m d) (a : Mixed v t A n w c) :
    arranged v t A f (n+s+d) (w+m) d := by
  induction z generalizing n w c with
  | @output A f s m d h =>
    refine ⟨fun _ => 0,fun _ => by positivity,fun _ _ _ => le_rfl,fun i _ =>
      ⟨_,_,_,_,a,by omega,by omega,Set.Subset.rfl,?_⟩⟩
    by_cases b : i = 0
    · have e : rankCut (fun _ => 0) f i = f := by ext; simp [rankCut,b]
      rwa [e]
    exact ⟨fun _ => 0,a.sources (.inr ⟨_,rfl⟩),1,fun _ => by simp [rankCut,b]⟩
  | real r g h _ ih =>
    exact (ih (a.real r g h)).weaken (Set.subset_insert _ _) (by omega) (by omega)
  | @special A f s m d E _ g q h e b _ ih =>
    exact (ih (a.special (q:=q) e b)).weaken (Set.subset_insert _ _) (by omega) (by omega)
  | branch h _ _ e g =>
    refine (e a).combine (g a) l h ?_
    obtain ⟨u,p,b,e⟩ := h
    exact fun x y z t => (e _).mpr (((e x).mp t).trans (a.respects u p x y z))

theorem Adaptive.ranked (l : 2 ≤ t) (u : Adaptive v f s t m d) :
    Ranked v f (s+d) t m d := by
  obtain ⟨r,p,q,j⟩ := Program.arrange l u (Mixed.start (v:=v) (t:=t))
  refine ⟨r,p,q,fun i h => ?_⟩
  obtain ⟨_,_,_,_,z,g,t,_,l⟩ := j i h
  exact ⟨_,_,_,_,z,by omega,by omega,l⟩

theorem AdaptiveCoins.ranked (l : 2 ≤ t) (u : AdaptiveCoins v f s t m d) :
    RankedCoins v f (s+d) t m d := by
  obtain ⟨K,o,c,b,h,z⟩ := u
  exact ⟨K,o,c,b,fun i => (h i).ranked l,z⟩

end

/-! ### Cut Scale -/

section
variable {a d b g n j k s m w r K l t h Q L : ℕ}

def stepSize (a b : ℕ) := 2^(2*((a-8)*b-8))

def baseStep (a : ℕ) := stepSize a (2^(4*a))

def scaleCap (a L : ℕ) := max (baseStep a) L

theorem step_rise (a b : ℕ) : stepSize a (b+1) ≤ 2^(2*a)*stepSize a b := by
  unfold stepSize
  rw [← pow_add,mul_add (a-8),mul_one]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem step_square (a b : ℕ) : (stepSize a (b+1))^2 ≤ 2^(4*a)*(stepSize a b)^2 := by
  refine (Nat.pow_le_pow_left (step_rise a b) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,show 2*a*2 = 4*a by omega]

theorem pick_scale (bp : 2^(4*a) ≤ b) (z : L ≤ stepSize a b)
    (u : m ≤ (stepSize a b)^16) :
    ∃ i, 2^(4*a) ≤ i ∧ i ≤ b ∧ L ≤ stepSize a i ∧ m ≤ (stepSize a i)^16 ∧
      (stepSize a i)^2 + m ≤ 2^(4*a+1)*((scaleCap a L)^2+m) := by
  let P (i) := 2^(4*a) ≤ i ∧ L ≤ stepSize a i ∧ m ≤ (stepSize a i)^16
  have h : ∃ i, P i := ⟨b,bp,z,u⟩
  let i := Nat.find h
  obtain ⟨f,g,t⟩ := Nat.find_spec h
  change 2^(4*a) ≤ i at f
  refine ⟨i,f,Nat.find_min' h ⟨bp,z,u⟩,g,t,?_⟩
  have c : L ≤ scaleCap a L := le_max_right _ _
  have d : (stepSize a i)^2 ≤ 2^(4*a)*((scaleCap a L)^2+m) := by
    by_cases e : i = 2^(4*a)
    · rw [e]
      exact le_trans (Nat.pow_le_pow_left (show baseStep a ≤ scaleCap a L from le_max_left _ _) 2)
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have ip : 0 < i := lt_of_lt_of_le (by positivity) f
    have o : ¬P (i-1) := Nat.find_min h (show i-1 < i by omega)
    have y : (stepSize a (i-1))^2 ≤ (scaleCap a L)^2+m := by
      by_cases u : L ≤ stepSize a (i-1)
      · have q : ¬m ≤ stepSize a (i-1)^16 := fun l => o ⟨by omega,u,l⟩
        have v : 0 < stepSize a (i-1) := by unfold stepSize; positivity
        exact (Nat.pow_le_pow_right v (by decide : 2 ≤ 16)).trans (by omega)
      exact (Nat.pow_le_pow_left (by omega : stepSize a (i-1) ≤ scaleCap a L) 2).trans (by omega)
    have a1 := step_square a (i-1)
    rw [Nat.sub_add_cancel (by omega)] at a1
    exact a1.trans (Nat.mul_le_mul_left _ y)
  have e : m ≤ 2^(4*a)*((scaleCap a L)^2+m) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [pow_succ 2 (4*a),mul_right_comm]
  omega

end

end MonotoneClique

#print axioms MonotoneClique.AdaptiveCoins.exact
#print axioms MonotoneClique.Mixed.respects
#print axioms MonotoneClique.fromSet.weaken
#print axioms MonotoneClique.joinGate_mono
#print axioms MonotoneClique.fromSet.join
#print axioms MonotoneClique.arranged.weaken
#print axioms MonotoneClique.arranged.combine
#print axioms MonotoneClique.Mixed.sources
#print axioms MonotoneClique.Program.arrange
#print axioms MonotoneClique.Adaptive.ranked
#print axioms MonotoneClique.AdaptiveCoins.ranked
#print axioms MonotoneClique.step_rise
#print axioms MonotoneClique.step_square
#print axioms MonotoneClique.pick_scale
