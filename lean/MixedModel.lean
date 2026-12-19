import Model

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Mixed -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}

def compareAt (g : E → X → ℝ) (q : E → ℝ) (x : X) : Bit E := fun i => q i ≤ g i x

def booleanGate (g : E → X → ℝ) (q : E → ℝ) (h : Bit (Bit E)) (x : X) :=
  flag (h (compareAt g q x))

def loadAt [Fintype E] (g : E → X → ℝ) (q : E → ℝ) (x : X) :=
  ∑ i, flag (compareAt g q x i)

/-- Ordinary gates compute arbitrary nondecreasing functions of at most t reals.
A special gate takes Boolean inputs obtained by thresholding real wires,
computes any monotone Boolean function and returns zero or one. Its fan-in
is charged to m. Both kinds of gate count toward s. -/
inductive Mixed {X I : Type} (v : I → Bit X) (t : ℕ) :
    Set (X → ℝ) → ℕ → ℕ → (X → ℝ) → Prop where
  | start : Mixed v t (inputsReal v) 0 0 (fun _ => 0)
  | real {A : Set (X → ℝ)} {s m : ℕ} {c : X → ℝ} {E : Type} [Fintype E] {g : E → X → ℝ} {h : (E → ℝ) → ℝ} :
      Mixed v t A s m c → Fintype.card E ≤ t → (∀ i, g i ∈ A) → Monotone h →
      Mixed v t (insert (fun z => h (fun i => g i z)) A) (s+1) m c
  | special {A : Set (X → ℝ)} {s m : ℕ} {c : X → ℝ} {E : Type} [Fintype E] {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} :
      Mixed v t A s m c → (∀ i, g i ∈ A) → Monotone h →
      Mixed v t (insert (booleanGate g q h) A) (s+1) (m+Fintype.card E)
        (fun x => c x + loadAt g q x)

def MixedCircuit (v : I → Bit X) (f : Bit X) (s t m : ℕ) :=
  ∃ A n w c, Mixed v t A n w c ∧ n ≤ s ∧ w ≤ m ∧
    ∃ g ∈ A, ∃ q : ℝ, ∀ x, f x ↔ q ≤ g x

def MixedCoins (v : I → Bit X) (f : Bit X) (s t m : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (b : K → Bit X),
    (∀ k, MixedCircuit v (b k) s t m) ∧ Good c b f

theorem MixedCoins.exact (a : MixedCircuit v f s t m) : MixedCoins v f s t m := by
  let b : Coin Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  refine ⟨Unit,inferInstance,b,fun _ => f,fun _ => a,?_⟩
  intro x
  rw [Coin.const]
  constructor
  · intro hx; rw [flag_yes hx]; norm_num
  · intro hx; rw [flag_no hx]; norm_num

theorem Mixed.bounded (a : Mixed v t A s m c) (x : X) : 0 ≤ c x ∧ c x ≤ m := by
  induction a with
  | start => simp
  | real _ _ _ _ ih => exact ih
  | @special A s m c E _ g q h _ _ _ ih =>
    rw [Nat.cast_add]
    refine ⟨add_nonneg ih.1 (sum_nonneg fun _ _ => flag_nn _),add_le_add ih.2 ?_⟩
    refine (sum_le_sum (s:=univ) (fun i _ => flag_le (compareAt g q x i))).trans_eq ?_
    simp

def boolOp (q : E → ℝ) (h : Bit (Bit E)) (p : E → ℝ) := flag (h (fun i => q i ≤ p i))

theorem boolOp_mono (q : E → ℝ) (a : Monotone h) : Monotone (boolOp q h) :=
  fun _ _ t => flag_mono (a (fun i b => le_trans b (t i)))

end

/-! ### Routes -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {R : Bit X}

def tells (B : Set (X → ℝ)) (f : Bit X) :=
  ∃ g ∈ B, ∃ a : ℝ, ∀ x, f x ↔ a ≤ g x

def carriesAll (L : Finset (Bit X)) (y x : X) := ∀ h ∈ L, h y → h x

def route (v : I → Bit X) (k : ℕ) (A : Set (X → ℝ)) (s m : ℕ) (R : Bit X) :=
  ∃ B n, ∃ (L : Finset (Bit X)), WideRun k (inputsReal v) B n ∧ n ≤ s ∧ L.card ≤ m ∧
    (∀ f ∈ L, tells B f) ∧
    ∀ f ∈ A, ∃ g ∈ B, (∀ y, R y → f y ≤ g y) ∧
      ∀ y, R y → ∀ x, carriesAll L y x → g x ≤ f x

theorem WideRun.keeps (z : WideRun k A B s) : A ⊆ B := by
  induction z with
  | start => exact Set.Subset.rfl
  | combine _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem route.real [Fintype E] {r : (E → ℝ) → ℝ} (z : route v k A s m R)
    (n : Fintype.card E ≤ k) (a : ∀ i, g i ∈ A) (b : Monotone r) (m' : ℕ) (o : m ≤ m') :
    route v k (insert (fun x => r (fun i => g i x)) A) (s+1) m' R := by
  obtain ⟨B,u,L,y,f,l,t,w⟩ := z
  choose G c d q using fun i => w _ (a i)
  refine ⟨_,_,L,y.combine n c b,by omega,by omega,?_,?_⟩
  · intro p e
    obtain ⟨h,j,m⟩ := t p e
    exact ⟨_,Set.mem_insert_of_mem _ j,m⟩
  rintro _ (rfl|e)
  · exact ⟨_,Set.mem_insert _ _,fun x a => b (fun i => d i x a),
      fun y h x f => b (fun i => q i _ h _ f)⟩
  obtain ⟨_,z,v⟩ := w _ e
  exact ⟨_,Set.mem_insert_of_mem _ z,v⟩

theorem route.branch [Fintype E] (z : route v k A s m R)
    (a : ∀ i, g i ∈ A) (u : Monotone h) (q : E → ℝ) (b : Bool) :
    route v k (insert (booleanGate g q h) A) (s+1) (m+Fintype.card E)
      (fun x => R x ∧ decide (h (compareAt g q x)) = b) := by
  obtain ⟨B,n,L,t,f,l,o,w⟩ := z
  choose G c d e using fun i => w _ (a i)
  let H (i : E) (x : X) := q i ≤ G i x
  let D := L ∪ univ.image H
  have y : D.card ≤ m+Fintype.card E :=
    (card_union_le _ _).trans (Nat.add_le_add l (card_image_le.trans_eq (card_univ)))
  have sub {y x} (v : carriesAll D y x) : carriesAll L y x :=
    fun f a => v f (mem_union_left _ a)
  refine ⟨B,n,D,t,by omega,y,?_,?_⟩
  · intro p v
    rcases mem_union.mp v with j|j
    · exact o _ j
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    exact ⟨_,c i,q i,fun _ => Iff.rfl⟩
  rintro _ (rfl|j)
  · refine ⟨fun _ => flag (b=true),t.keeps (.inr ⟨_,rfl⟩),?_,?_⟩
    · rintro x ⟨_,rfl⟩
      exact flag_mono (fun a => decide_eq_true a)
    rintro y ⟨j,rfl⟩ x v
    apply flag_mono
    intro p
    refine u ?_ (of_decide_eq_true p)
    intro i a
    exact (v (H i) (mem_union_right _ (mem_image_of_mem H (mem_univ i)))
      (le_trans a (d i _ j))).trans (e i _ j _ (sub v))
  obtain ⟨_,b,l,r⟩ := w _ j
  exact ⟨_,b,fun i g => l i g.1,fun i g z d => r i g.1 z (sub d)⟩

end

/-! ### Branches -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {R : Bit X}

theorem Mixed.routes (u : t ≤ k) (a : Mixed v t A s m c) :
    ∃ (J : Type) (_ : Fintype J) (R : J → Bit X) (d : ℕ), Fintype.card J = 2^d ∧
      k*d ≤ m ∧ (∀ z, ∃ i, R i z) ∧ ∀ i, route v k A s m (R i) := by
  induction a with
  | start =>
    refine ⟨Unit,inferInstance,fun _ _ => True,0,by simp,by simp,by simp,fun _ =>
      ⟨_,_,∅,.start,le_rfl,le_rfl,by simp,fun f g => ⟨_,g,fun _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩⟩⟩
  | real _ n a b ih =>
    obtain ⟨J,o,R,d,e,w,g,j⟩ := ih
    exact ⟨J,o,R,d,e,w,g,fun i => (j i).real (n.trans u) a b _ le_rfl⟩
  | @special A s m c E _ g q h _ a b ih =>
    obtain ⟨J,o,R,d,e,w,z,j⟩ := ih
    by_cases l : Fintype.card E ≤ k
    · exact ⟨J,o,R,d,e,by omega,z,fun i =>
        (j i).real l a (boolOp_mono q b) _ (by omega)⟩
    refine ⟨J × Bool,inferInstance,fun i x => R i.1 x ∧ decide (h (compareAt g q x)) = i.2,
      d+1,by simp [e,pow_succ],by rw [Nat.mul_add];omega,?_,fun i => (j i.1).branch a b q i.2⟩
    intro x
    obtain ⟨i,l⟩ := z x
    exact ⟨⟨i,_⟩,l,rfl⟩

theorem route.output (u : route v k A s m R) (a : tells A f) :
    ∃ B n, ∃ L : Finset (Bit X), WideRun k (inputsReal v) B n ∧ n ≤ s ∧
      L.card ≤ m+1 ∧ (∀ l ∈ L, tells B l) ∧
      ∀ y, R y → f y → ∀ x, carriesAll L y x → f x := by
  obtain ⟨B,n,L,h,e,g,w,z⟩ := u
  obtain ⟨r,y,t,b⟩ := a
  obtain ⟨G,c,d,l⟩ := z _ y
  let j (x) := t ≤ G x
  refine ⟨B,n,insert j L,h,e,(card_insert_le _ _).trans (by omega),?_,?_⟩
  · intro v u
    rcases mem_insert.mp u with rfl|r
    · exact ⟨_,c,t,fun _ => Iff.rfl⟩
    exact w _ r
  intro a h o x v
  have s : carriesAll L a x := fun i t => v i (mem_insert_of_mem t)
  exact (b x).mpr ((v j (mem_insert_self _ _) (((b _).mp o).trans
    (d _ h))).trans (l a h x s))

end

/-! ### Mixed Pull -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {w : J → Bit Y}

theorem Mixed.pull (h : Mixed v t A s m c) (φ : Y → X)
    (z : ∀ i, v i ∘ φ ∈ source w) :
    ∃ C, Mixed w t C s m (c ∘ φ) ∧ ∀ f ∈ A, f ∘ φ ∈ C := by
  have d : ∀ g ∈ inputsReal v, g ∘ φ ∈ inputsReal w := by
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · rcases z i with ⟨j,q⟩|q
      · exact .inl ⟨j,by rw [q]; rfl⟩
      change (fun y => flag ((v i ∘ φ) y)) ∈ _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
      rcases q with l|l <;> rw [l] <;> exact .inr ⟨_,rfl⟩
    exact .inr ⟨a,rfl⟩
  induction h with
  | start => exact ⟨_,.start,d⟩
  | real _ n j r ih =>
    obtain ⟨_,u,a⟩ := ih
    refine ⟨_,u.real n (fun k => a _ (j k)) r,?_⟩
    rintro _ (rfl|l)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (a _ l)
  | @special A s m c E _ g q h _ j r ih =>
    obtain ⟨_,u,a⟩ := ih
    refine ⟨_,u.special (q:=q) (fun k => a _ (j k)) r,?_⟩
    rintro _ (rfl|l)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (a _ l)

theorem Mixed.project (h : Mixed v t A s m c) (l : tells A f) (φ : Y → X)
    (z : ∀ i, v i ∘ φ ∈ source w) :
    ∃ C, Mixed w t C s m (c ∘ φ) ∧ tells C (f ∘ φ) := by
  obtain ⟨C,p,i⟩ := h.pull φ z
  obtain ⟨g,a,q,e⟩ := l
  exact ⟨_,p,_,i g a,q,fun y => e (φ y)⟩

theorem MixedCircuit.project (h : MixedCircuit v f s t m) (φ : Y → X)
    (z : ∀ i, v i ∘ φ ∈ source w) : MixedCircuit w (f ∘ φ) s t m := by
  obtain ⟨A,n,b,c,h,e,r,l⟩ := h
  obtain ⟨C,a,i⟩ := h.project l φ z
  exact ⟨_,_,_,_,a,e,r,i⟩

theorem MixedCoins.project (h : MixedCoins v f s t m) (φ : Y → X)
    (z : ∀ i, v i ∘ φ ∈ source w) : MixedCoins w (f ∘ φ) s t m := by
  obtain ⟨K,i,c,f,r,g⟩ := h
  exact ⟨K,i,c,fun k => f k ∘ φ,fun k => (r k).project φ z,fun y => g (φ y)⟩

end

end MonotoneClique

#print axioms MonotoneClique.MixedCoins.exact
#print axioms MonotoneClique.Mixed.bounded
#print axioms MonotoneClique.boolOp_mono
#print axioms MonotoneClique.WideRun.keeps
#print axioms MonotoneClique.route.real
#print axioms MonotoneClique.route.branch
#print axioms MonotoneClique.Mixed.routes
#print axioms MonotoneClique.route.output
#print axioms MonotoneClique.Mixed.pull
#print axioms MonotoneClique.Mixed.project
#print axioms MonotoneClique.MixedCircuit.project
#print axioms MonotoneClique.MixedCoins.project
