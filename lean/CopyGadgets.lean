import Packing
import Encoding

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Dock Sites -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}

abbrev Rack (V M H D G A : Type) := (M × V) ⊕ (M × H) ⊕ (Fin 2 × D × G × A)
abbrev Loc (S H D : Type) := S ⊕ H ⊕ (Fin 2 × D)

variable (r : Batches M I D)

def Batches.reserved (H : Type) (S : Type) (m : M) : Loc S H I ↪ Loc S H D :=
  ⟨Sum.map id (Sum.map id (fun i => (i.1,r.port m i.1 i.2))),by
    rintro (i|i|⟨s,i⟩) (j|j|⟨t,j⟩) <;> simp
    rintro rfl h
    exact ⟨rfl,(r.port _ _).injective h⟩⟩

def locate (p : Panel X S V) : Rack V M H D G A → Loc S H D
  | .inl a => .inl (p.slot a.2)
  | .inr (.inl b) => .inr (.inl b.2)
  | .inr (.inr a) => .inr (.inr (a.1,a.2.1))

def dock (s : Fin 2) (d : D) (g : G) (a : A) : Rack V M H D G A := .inr (.inr (s,d,g,a))

def Batches.place (p : Panel X S V) (c : X → I → Fin 2 → A)
    (b : Code M G) (x : X) : Loc S H I → Rack V M H D G A
  | .inl i => .inl (b.1,p.tile x i)
  | .inr (.inl j) => .inr (.inl (b.1,j))
  | .inr (.inr i) => dock i.1 (r.port b.1 i.1 i.2) (b.2 i.1) (c x i.2 i.1)

theorem Batches.locate (b : Code M G) (x : X) (i : Loc S H I) :
    MonotoneClique.locate p (r.place p c b x i) = r.reserved H S b.1 i := by
  rcases i with i|i|i
  · rw [place,MonotoneClique.locate,p.index]; rfl
  · rfl
  rfl

theorem Batches.placed (p : Panel X S V) (c : X → I → Fin 2 → A)
    (b : Code M G) (x : X) :
    Function.Injective (r.place (H:=H) p c b x) := by
  intro i j h
  exact (r.reserved H S b.1).injective (by rw [← r.locate (c:=c) (p:=p) b x,h,r.locate])

end

/-! ### Engine -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable (r : Batches M I D) {b d : Code M G} {x y : X}
    {v u : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}

def Batches.onRow (p : Panel X S V) (c : X → I → Fin 2 → A) (b : Code M G)
    (x : X) (v : Rack V M H D G A) :=
  ∃ i, r.place p c b x i = v

theorem Batches.control {m : M} {v : V} :
    r.onRow (H:=H) p c b x (.inl (m,v)) ↔ b.1 = m ∧ ∃ j, p.tile x j = v := by
  constructor
  · rintro ⟨i|i|i,h⟩
    · have d := Prod.mk.inj (Sum.inl.inj h)
      exact ⟨d.1,i,d.2⟩
    · contradiction
    contradiction
  rintro ⟨rfl,i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem Batches.signal {s : Fin 2} {i : D} {a : A} {g : G} :
    r.onRow (H:=H) p c b x (dock s i g a) ↔
    ∃ j, r.port b.1 s j = i ∧ b.2 s = g ∧ c x j s = a := by
  constructor
  · rintro ⟨j|j|⟨t,j⟩,h⟩
    · contradiction
    · simp [place,dock] at h
    simp only [place,dock,Sum.inr.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    exact ⟨_,h⟩
  rintro ⟨j,rfl,rfl,rfl⟩
  exact ⟨.inr (.inr (s,j)),rfl⟩

def Batches.compatible (p : Panel X S V) (c : X → I → Fin 2 → A) (f : Bit X)
    (v u : Rack V M H D G A) :=
  ∃ (b : Code M G) (x : X), f x ∧ r.onRow p c b x v ∧ r.onRow p c b x u

def Batches.demands (E : Edge (Rack V M H D G A) 2)
    (a : Code M G × (I × (Fin 2 → A))) :=
  ∀ s, dock s (r.port a.1.1 s a.2.1) (a.1.2 s) (a.2.2 s) ∈ E.val

theorem Batches.dock_unique (s : Fin 2) {i j : D} {g h : G} {a t : A}
    (u : dock s i g a ∈ E.val) (v : dock s j h t ∈ E.val)
    {d : Fin 2} {k : D} {g' : G} {a' : A} (b : s ≠ d)
    (w : dock d k g' a' ∈ E.val) : i = j ∧ g = h ∧ a = t := by
  have q : dock (V:=V) (H:=H) (M:=M) s i g a ≠ dock d k g' a' := by simp [dock,b]
  have e : E.val = {dock s i g a,dock d k g' a'} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr w))
      (by rw [E.property,card_pair q])
  rw [e] at v
  simpa [dock,b,eq_comm] using v

end

/-! ### Batch Graph -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable (r : Batches M I D) {b d : Code M G} {x y : X}
    {v u : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}

abbrev TestKey (M G I A : Type) := Code M G × (I × (Fin 2 → A))

theorem Batches.distinct (E : Edge (Rack V M H D G A) 2) (a b : TestKey M G I A)
    (u : r.demands E a) (v : r.demands E b) : a = b := by
  have e (s : Fin 2) : r.port a.1.1 s a.2.1 = r.port b.1.1 s b.2.1 ∧
      a.1.2 s = b.1.2 s ∧ a.2.2 s = b.2.2 s := by
    obtain ⟨d,q⟩ : ∃ d : Fin 2, s ≠ d := by
      by_cases z : s = 0
      · exact ⟨1,z ▸ (by decide : (0:Fin 2) ≠ 1)⟩
      exact ⟨0,z⟩
    exact Batches.dock_unique s (u s) (v s) q (u d)
  have t := r.induced a.1.1 b.1.1 a.2.1 (fun _ => b.2.1) (fun s => (e s).1)
  have h := (e 0).1
  rw [t] at h
  exact Prod.ext (Prod.ext t (funext fun s => (e s).2.1)) (Prod.ext
    ((r.port _ _).injective h) (funext fun s => (e s).2.2))

def Batches.graph (p : Panel X S V) (c : X → I → Fin 2 → A) (f : Bit X)
    (z : Bit (TestKey M G I A)) (E : Edge (Rack V M H D G A) 2) :=
  (∀ v ∈ E.val, ∀ u ∈ E.val, r.compatible p c f v u) ∧ ∀ a, r.demands E a → z a

theorem Batches.wire (f : Bit X) (E : Edge (Rack V M H D G A) 2) :
    entry E ∘ r.graph p c f ∈ source query :=
  literal query (r.demands E) (r.distinct E)

def Batches.allowed (p : Panel X S V) (c : X → I → Fin 2 → A) (f : Bit X)
    (z : Bit (TestKey M G I A)) (R : Finset (Rack V M H D G A)) :=
  (∀ v ∈ R, ∀ u ∈ R, r.compatible p c f v u) ∧
  ∀ a : TestKey M G I A, (∀ s, dock s (r.port a.1.1 s a.2.1) (a.1.2 s) (a.2.2 s) ∈ R) → z a

variable {r : Batches M I D} {z : Bit (TestKey M G I A)}

theorem Batches.allowed.up (h : r.allowed p c f z R) :
    completeOn (r.graph p c f z) R :=
  fun _ u => ⟨fun _ e _ a => h.1 _ (u e) _ (u a),fun i v => h.2 i (fun j => u (v j))⟩

theorem Batches.down (h : completeOn (r.graph p c f z) R) (m : 2 ≤ R.card) :
    r.allowed p c f z R := by
  constructor
  · intro v a u b
    obtain ⟨T,d,w,t⟩ := h.pair m le_rfl a b
    exact d.1 _ w _ t
  intro a e
  let F (s : Fin 2) : Rack V M H D G A := dock s (r.port a.1.1 s a.2.1) (a.1.2 s) (a.2.2 s)
  have l : univ.image F ⊆ R := by
    intro v w
    obtain ⟨s,_,rfl⟩ := mem_image.mp w
    exact e s
  have j : (univ.image F).card ≤ 2 := card_image_le.trans
    (by rw [card_univ,Fintype.card_fin])
  obtain ⟨T,u,v⟩ := h.small m l j
  exact u.2 a (fun s => v (mem_image_of_mem F (mem_univ s)))

end

/-! ### Place Copy -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable {r : Batches M I D} {b d : Code M G} {x y : X}
    {v u : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}
variable {z : Bit (TestKey M G I A)}
    [Fintype S] [Fintype I] [Fintype H]

theorem Batches.enough (r : Batches M I D) (y : copies (Code M G) (Certified c f) z) :
    Clique (Rack V M H D G A) 2 (Fintype.card (Loc S H I)) (r.graph p c f z) := by
  obtain ⟨b,x,g,t⟩ := y
  let F : Loc S H I → Rack V M H D G A := r.place p c b x
  let W := univ.image F
  have m : ∀ v ∈ W, r.onRow p c b x v := by
    intro v u
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact ⟨i,rfl⟩
  refine ⟨W,by rw [show W = univ.image F from rfl,card_image_of_injective _ (r.placed _ _ _ _),
    card_univ],Batches.allowed.up ⟨fun _ l _ k => ⟨b,x,g,m _ l,m _ k⟩,?_⟩⟩
  rintro ⟨⟨a,u⟩,i,w⟩ q
  choose j e using (fun s => (r.signal.mp (m _ (q s))))
  have c1 : a = b.1 := r.induced _ _ i j (fun s => (e s).1.symm)
  subst a
  have d : j = fun _ => i := funext fun s => (r.port _ _).injective (e s).1
  have h : u = b.2 := funext fun s => (e s).2.1.symm
  have y : w = c x i := funext fun s => by
    have v : c x (j s) s = w s := (e s).2.2
    rw [d] at v
    exact v.symm
  subst u w
  exact t i

omit [Fintype S] [Fintype I] [Fintype H] in
theorem Batches.allowed.injective (u : r.allowed p c f z R) :
    Set.InjOn (MonotoneClique.locate p) (R : Set (Rack V M H D G A)) := by
  intro v a w b e
  obtain ⟨s,x,_,⟨i,rfl⟩,⟨j,rfl⟩⟩ := u.1 v a w b
  change MonotoneClique.locate p _ = MonotoneClique.locate p _ at e
  rw [r.locate,r.locate] at e
  rw [(r.reserved _ _ _).injective e]

def tagged (v : Rack V M H D G A) (m : M) :=
  (∃ t, v = .inl (m,t)) ∨ ∃ i, v = .inr (.inl (m,i))

omit [Fintype S] [Fintype I] [Fintype H] in
theorem Batches.tag {m : M} (t : tagged v m) (u : r.onRow p c b x v) : b.1 = m := by
  rcases t with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (r.control.mp u).1
  obtain ⟨i|i|i,h⟩ := u
  · contradiction
  · exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
  simp [place,dock] at h

end

/-! ### Tagged Slots -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable {r : Batches M I D} {b d : Code M G} {x y : X}
    {v : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}
variable {z : Bit (TestKey M G I A)}
    [Fintype S] [Fintype I] [Fintype H]

variable [Fintype D]
variable (u : r.allowed p c f z R) (size : R.card = Fintype.card (Loc S H I))

include u size in
omit [Fintype D] in
theorem Batches.allowed.cover {m : M} (b : v ∈ R) (g : tagged v m) :
    ∀ i : Loc S H I, ∃ a ∈ R, MonotoneClique.locate p a = r.reserved H S m i := by
  have h : R.image (MonotoneClique.locate p) ⊆ univ.image (r.reserved H S m) := by
    intro i e
    obtain ⟨a,z,rfl⟩ := mem_image.mp e
    obtain ⟨d,x,_,l,⟨j,rfl⟩⟩ := u.1 _ b _ z
    exact mem_image.mpr ⟨j,mem_univ _,by rw [r.locate,Batches.tag g l]⟩
  have w := eq_of_subset_of_card_le h (by
    rw [card_image_of_injective _ (r.reserved H S m).injective,card_univ,
      card_image_of_injOn u.injective,size])
  intro i
  exact mem_image.mp (w.symm ▸ mem_image_of_mem (r.reserved H S m) (mem_univ i))

end

/-! ### Assigned -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable {r : Batches M I D} {d : Code M G} {x y : X}
    {v : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}
variable {z : Bit (TestKey M G I A)}
    [Fintype S] [Fintype I] [Fintype H]
variable (u : r.allowed p c f z R) (size : R.card = Fintype.card (Loc S H I))
    {m : M} (b : v ∈ R) (g : tagged v m)

include u size b g in
theorem Batches.allowed.panel_slot (i : S) :
    ∃ w, (Sum.inl (m,w) : Rack V M H D G A) ∈ R ∧ p.slot w = i := by
  obtain ⟨a,h,t⟩ := u.cover size b g (.inl i)
  obtain ⟨d,x,_,l,⟨j,rfl⟩⟩ := u.1 _ b _ h
  have z := Batches.tag g l
  rw [r.locate,z] at t
  have eq := (r.reserved _ _ _).injective t
  subst j
  rw [Batches.place,z] at h
  exact ⟨_,h,p.index _ _⟩

include u size b g in
theorem Batches.allowed.data_slot (s : Fin 2) (i : I) :
    ∃ t a, (dock (H:=H) (V:=V) (M:=M) s (r.port m s i) t a) ∈ R := by
  obtain ⟨a,h,t⟩ := u.cover size b g (.inr (.inr (s,i)))
  obtain ⟨d,x,_,l,⟨j,rfl⟩⟩ := u.1 _ b _ h
  have z := Batches.tag g l
  rw [r.locate,z] at t
  have eq := (r.reserved _ _ _).injective t
  subst j
  simp only [Batches.place,z] at h
  exact ⟨_,_,h⟩

include u size b g in
theorem Batches.allowed.assignment (h : f ∈ p.shows) :
    ∃ x, f x ∧ ∀ i, (Sum.inl (m,p.tile x i) : Rack V M H D G A) ∈ R := by
  choose w a t using u.panel_slot size b g
  have pair (i j : S) : ∃ x, f x ∧ p.tile x i = w i ∧ p.tile x j = w j := by
    obtain ⟨d,x,h,q,e⟩ := u.1 _ (a i) _ (a j)
    obtain ⟨l,m⟩ := (r.control.mp q).2
    obtain ⟨s,n⟩ := (r.control.mp e).2
    have il := t i
    have js := t j
    rw [← m,p.index] at il
    rw [← n,p.index] at js
    subst l s
    exact ⟨x,h,m,n⟩
  obtain ⟨x,q⟩ := p.glue w (fun i j => (pair i j).imp fun _ v => v.2)
  obtain ⟨j,t⟩ := h
  obtain ⟨y,h,e,_⟩ := pair j j
  refine ⟨x,?_,fun i => by rw [q]; exact a i⟩
  rwa [t x y (by rw [q,e])]


include u size b g in
theorem Batches.allowed.unpack [Nonempty I] (h : f ∈ p.shows)
    (read : ∀ i s, ∃ j, p.reads j (fun x => c x i s)) :
    copies (Code M G) (Certified c f) z := by
  obtain ⟨x,hx,ctrl⟩ := u.assignment size b g h
  choose t a data using u.data_slot size b g
  let i0 := Classical.arbitrary I
  have gr (s : Fin 2) (i : I) : t s i0 = t s i := by
    obtain ⟨w,y,_,q,e⟩ := u.1 _ (data s i0) _ (data s i)
    obtain ⟨_,_,d,_⟩ := r.signal.mp q
    obtain ⟨_,_,l,_⟩ := r.signal.mp e
    exact d.symm.trans l
  have key (s : Fin 2) (i : I) : c x i s = a s i := by
    obtain ⟨j,q⟩ := read i s
    obtain ⟨w,y,_,e,l⟩ := u.1 _ (ctrl j) _ (data s i)
    obtain ⟨h,k,t⟩ := r.control.mp e
    obtain ⟨i',z,_,d⟩ := r.signal.mp l
    rw [h] at z
    have r0 := (r.port m s).injective z
    subst i'
    have b0 := p.indices t
    subst k
    exact (q x y t.symm).trans d
  refine ⟨(m,fun s => t s i0),x,hx,fun i => u.2 ((m,fun s => t s i0),i,c x i) ?_⟩
  intro s
  change dock s (r.port m s i) (t s i0) (c x i s) ∈ R
  rw [gr s i,key]
  exact data s i

end

end MonotoneClique

#print axioms MonotoneClique.Batches.locate
#print axioms MonotoneClique.Batches.placed
#print axioms MonotoneClique.Batches.control
#print axioms MonotoneClique.Batches.signal
#print axioms MonotoneClique.Batches.dock_unique
#print axioms MonotoneClique.Batches.distinct
#print axioms MonotoneClique.Batches.wire
#print axioms MonotoneClique.Batches.allowed.up
#print axioms MonotoneClique.Batches.down
#print axioms MonotoneClique.Batches.enough
#print axioms MonotoneClique.Batches.allowed.injective
#print axioms MonotoneClique.Batches.tag
#print axioms MonotoneClique.Batches.allowed.cover
#print axioms MonotoneClique.Batches.allowed.panel_slot
#print axioms MonotoneClique.Batches.allowed.data_slot
#print axioms MonotoneClique.Batches.allowed.assignment
#print axioms MonotoneClique.Batches.allowed.unpack
