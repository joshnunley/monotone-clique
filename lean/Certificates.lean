import Model
import Transversals
import Labels

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Panel -/

section
/-- A certificate is displayed in slots. Pairwise compatible observations have a
simultaneous realization. The slots can have different numbers of possible values. -/
structure Panel (X S V : Type) where
  slot : V → S
  tile : X → S → V
  index : ∀ x i, slot (tile x i) = i
  glue : ∀ w : S → V, (∀ i j, ∃ x, tile x i = w i ∧ tile x j = w j) →
    ∃ x, tile x = w

variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}

theorem Panel.indices (p : Panel X S V) {x y : X} {i j : S}
    (h : p.tile x i = p.tile y j) : i = j := by
  rw [← p.index x i,h,p.index]

theorem Panel.inj (p : Panel X S V) (x : X) : Function.Injective (p.tile x) :=
  fun _ _ => p.indices

def Panel.reads (p : Panel X S V) (i : S) (f : X → D) :=
  ∀ x y, p.tile x i = p.tile y i → f x = f y

def Panel.shows (p : Panel X S V) : Pool X := {f | ∃ i, p.reads i f}

theorem Panel.const [Nonempty S] (p : Panel X S V) (a : Prop) :
    (fun _ => a) ∈ p.shows :=
  ⟨Classical.arbitrary _,fun _ _ _ => rfl⟩

structure Refines (p : Panel X S V) (q : Panel X T W) where
  lift : S ↪ T
  recover : ∀ i x y, q.tile x (lift i) = q.tile y (lift i) → p.tile x i = p.tile y i

def Refines.id (p : Panel X S V) : Refines p p :=
  ⟨Function.Embedding.refl _,fun _ _ _ => _root_.id⟩

def Refines.thenLift (a : Refines p q) (b : Refines q u) : Refines p u :=
  ⟨a.lift.trans b.lift,fun i x y h => a.recover i x y (b.recover _ _ _ h)⟩

theorem Refines.reads (a : Refines p q) {i : S} {h : X → D} (e : p.reads i h) :
    q.reads (a.lift i) h := fun x y t => e x y (a.recover _ _ _ t)

theorem Refines.shows (a : Refines p q) : p.shows ⊆ q.shows := by
  rintro f ⟨i,h⟩
  exact ⟨_,a.reads h⟩

theorem decide_same {a b : Prop} [Decidable a] [Decidable b] (h : decide a = decide b) :
    a = b := by
  by_cases u : a <;> by_cases v : b <;> simp_all

def Panel.extend (p : Panel X S V) (hf : f ∈ p.shows) (hg : g ∈ p.shows) :
    Panel X (Option S) (V ⊕ (Bool × Bool)) where
  slot v := Sum.elim (fun w => some (p.slot w)) (fun _ => none) v
  tile x i := match i with
    | none => .inr (decide (f x),decide (g x))
    | some i => .inl (p.tile x i)
  index := by rintro x (_|i) <;> simp [p.index]
  glue := by
    intro w h
    have a (i : S) : ∃ v, Sum.inl v = w (some i) := by
      obtain ⟨x,l,_⟩ := h (some i) (some i)
      exact ⟨p.tile x i,l⟩
    choose v hv using a
    have b (i j : S) : ∃ x, p.tile x i = v i ∧ p.tile x j = v j := by
      obtain ⟨x,c,d⟩ := h (some i) (some j)
      exact ⟨x,Sum.inl.inj (c.trans (hv i).symm),Sum.inl.inj (d.trans (hv j).symm)⟩
    obtain ⟨x,rfl⟩ := p.glue v b
    refine ⟨x,?_⟩
    funext i
    cases i with
    | some i => exact hv i
    | none =>
      obtain ⟨j,u⟩ := hf
      obtain ⟨k,t⟩ := hg
      obtain ⟨y,c,d⟩ := h (some j) none
      obtain ⟨z,e,l⟩ := h (some k) none
      have r := u y x (Sum.inl.inj (c.trans (hv j).symm))
      have s := t z x (Sum.inl.inj (e.trans (hv k).symm))
      have m := Sum.inr.inj (d.trans l.symm)
      change (decide (f y),decide (g y)) = (decide (f z),decide (g z)) at m
      have n : g y = g x := (decide_same (a:=g y) (b:=g z) (congrArg Prod.snd m)).trans s
      simp only [r,n] at d
      exact d

end

/-! ### Display -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}

def Panel.grow (p : Panel X S V) (hf : f ∈ p.shows) (hg : g ∈ p.shows) :
    Refines p (p.extend hf hg) :=
  ⟨⟨some,fun _ _ => Option.some.inj⟩,fun _ _ _ => Sum.inl.inj⟩

theorem Panel.gate (p : Panel X S V) (hf : f ∈ p.shows) (hg : g ∈ p.shows)
    (op : Prop → Prop → Prop) :
    (fun x => op (f x) (g x)) ∈ (p.extend hf hg).shows := by
  refine ⟨none,?_⟩
  intro x y h
  have w : (decide (f x),decide (g x)) = (decide (f y),decide (g y)) := Sum.inr.inj h
  exact congrArg₂ op (decide_same (congrArg Prod.fst w)) (decide_same (congrArg Prod.snd w))

variable [Fintype S] [Fintype V]

def Display (p : Panel X S V) (A : Pool X) (s : ℕ) :=
  ∃ (T W : Type) (_ : Fintype T) (_ : Fintype W) (q : Panel X T W),
    Nonempty (Refines p q) ∧ A ⊆ q.shows ∧ Fintype.card T = Fintype.card S + s ∧
    Fintype.card W = Fintype.card V + 4*s

theorem Display.more (h : Display p A s) (a : f ∈ A) (b : g ∈ A)
    (op : Prop → Prop → Prop) :
    Display p (insert (fun x => op (f x) (g x)) A) (s+1) := by
  obtain ⟨T,W,it,iw,q,⟨l⟩,sub,j,k⟩ := h
  let r := q.grow (sub a) (sub b)
  refine ⟨_,_,inferInstance,inferInstance,q.extend (sub a) (sub b),⟨l.thenLift r⟩,
    Set.insert_subset (q.gate _ _ op) (sub.trans r.shows),?_,?_⟩
  · rw [Fintype.card_option,j]
    omega
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,k]
  omega

theorem Run.display (r : Run A B s t) (h : A ⊆ p.shows) : Display p B s := by
  induction r with
  | start => exact ⟨_,_,inferInstance,inferInstance,p,⟨.id p⟩,h,by simp,by simp⟩
  | conj _ a b ih => exact ih.more a b And
  | disj _ a b ih => exact ih.more a b Or
  | inv _ a ih => exact ih.more a a (fun v _ => ¬v)

theorem Makes.shown (r : Makes A f s t) (h : A ⊆ p.shows) :
    ∃ (T W : Type) (_ : Fintype T) (_ : Fintype W) (q : Panel X T W),
      Nonempty (Refines p q) ∧ f ∈ q.shows ∧ Fintype.card S ≤ Fintype.card T ∧
      Fintype.card T ≤ Fintype.card S + s ∧ Fintype.card W ≤ Fintype.card V + 4*s := by
  obtain ⟨B,u,t',g,w,v,_⟩ := r
  obtain ⟨T,W,it,iw,q,a,b,c,d⟩ := g.display h
  exact ⟨T,W,it,iw,q,a,b (w rfl),by omega,by omega,by omega⟩

end

/-! ### Decode -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}

variable [Fintype S]

def Panel.row (p : Panel X S V) (x : X) : Finset V := univ.image (p.tile x)

theorem Panel.row_card (p : Panel X S V) (x : X) : (p.row x).card = Fintype.card S := by
  rw [row,card_image_of_injective _ (p.inj x),card_univ]

theorem Panel.at_slot (p : Panel X S V) (x : X) {v : V} {i : S} (e : v ∈ p.row x)
    (a : p.slot v = i) : p.tile x i = v := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp e
  rw [p.index] at a
  rw [a]

theorem Panel.inside (p : Panel X S V) (x : X) (i : S) : p.tile x i ∈ p.row x :=
  mem_image_of_mem _ (mem_univ i)

theorem Panel.get (p : Panel X S V) {x y : X} {i : S} (h : p.tile x i ∈ p.row y) :
    p.tile y i = p.tile x i := p.at_slot y h (p.index x i)

theorem Panel.decode (p : Panel X S V) (u : f ∈ p.shows)
    (R : Finset V) (h : R.card = Fintype.card S)
    (a : ∀ v ∈ R, ∀ w ∈ R, ∃ x, f x ∧ v ∈ p.row x ∧ w ∈ p.row x) :
    ∃ x, f x ∧ p.row x = R := by
  have i : Set.InjOn p.slot R := by
    intro v hv w hw e
    obtain ⟨x,_,b,c⟩ := a v hv w hw
    exact (p.at_slot x b e).symm.trans (p.at_slot x c rfl)
  have m : R.image p.slot = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn i,h])
  have g (j : S) : ∃ v ∈ R, p.slot v = j := mem_image.mp (m.symm ▸ mem_univ j)
  choose w e d using g
  have k (i j : S) : ∃ x, f x ∧ p.tile x i = w i ∧ p.tile x j = w j := by
    obtain ⟨x,hx,b,c⟩ := a _ (e i) _ (e j)
    exact ⟨x,hx,p.at_slot x b (d i),p.at_slot x c (d j)⟩
  obtain ⟨x,rfl⟩ := p.glue w (fun i j => (k i j).imp fun _ t => t.2)
  obtain ⟨j,t⟩ := u
  obtain ⟨y,v,b,_⟩ := k j j
  refine ⟨x,(t y x b) ▸ v,eq_of_subset_of_card_le ?_ (by rw [h,p.row_card])⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact e i

end

/-! ### Projection -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}
variable {I J : Type} {c : X → I → J}

def Certified (c : X → I → J) (f : Bit X) : Bit (Bit (I × J)) :=
  fun z => ∃ x, f x ∧ ∀ i, z (i,c x i)

end

/-! ### Oracle -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}
variable {I J : Type} {c : X → I → J}
variable {d K m : ℕ}

/-- Each list reads one input on a designated set of d slots. -/
structure Oracle (d : ℕ) (p : Panel X S V) (c : X → I → J) where
  address : I × Fin d ↪ S
  read : ∀ i x y, (∀ j, p.tile x (address (i,j)) = p.tile y (address (i,j))) → c x i = c y i

def Oracle.move (b : Oracle d p c) (a : Refines p q) : Oracle d q c where
  address := b.address.trans a.lift
  read i x y h := b.read i x y (fun j => a.recover _ _ _ (h j))

variable (b : Oracle d p c)

def Oracle.cells (x : X) (i : I) : Edge V d :=
  ⟨univ.image (fun j => p.tile x (b.address (i,j))),by
    have g : Function.Injective (fun j => p.tile x (b.address (i,j))) :=
      fun _ _ h => congrArg Prod.snd (b.address.injective (p.indices h))
    rw [card_image_of_injective _ g,card_univ,Fintype.card_fin]⟩

theorem Oracle.cells_mem (x : X) (i : I) (j : Fin d) :
    p.tile x (b.address (i,j)) ∈ (b.cells x i).val :=
  mem_image_of_mem _ (mem_univ _)

def Oracle.asks (E : Edge V d) (a : I × J) :=
  ∃ x, a.2 = c x a.1 ∧ b.cells x a.1 = E

theorem Oracle.recover {x y : X} {i k : I} (h : b.cells x i = b.cells y k) (j : Fin d) :
    i = k ∧ p.tile x (b.address (i,j)) = p.tile y (b.address (k,j)) := by
  have u := b.cells_mem x i j
  rw [h] at u
  obtain ⟨l,_,g⟩ := mem_image.mp u
  have w : (k,l) = (i,j) := b.address.injective (p.indices g)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
  exact ⟨rfl,g.symm⟩

theorem Oracle.unique (h : 0 < d) (E : Edge V d) (a u : I × J)
    (s : b.asks E a) (t : b.asks E u) : a = u := by
  obtain ⟨x,w,rfl⟩ := s
  obtain ⟨y,e,l⟩ := t
  have i := (b.recover l.symm ⟨0,h⟩).1
  apply Prod.ext i
  rw [w,e,← i]
  apply b.read
  intro j
  rw [(b.recover l.symm j).2,i]

variable [Fintype S]

def Oracle.graph (f : Bit X) (z : Bit (I × J)) (E : Edge V d) :=
  (∃ x, f x ∧ E.val ⊆ p.row x) ∧ ∀ a, b.asks E a → z a

theorem Oracle.literal (h : 0 < d) (f : Bit X) (E : Edge V d) :
    entry E ∘ b.graph f ∈ source query :=
  MonotoneClique.literal query (b.asks E) (b.unique h E)

theorem Oracle.row {x : X} {z : Bit (I × J)} (h : f x) (hz : ∀ i, z (i,c x i)) :
    completeOn (b.graph f z) (p.row x) := by
  intro E e
  refine ⟨⟨x,h,e⟩,?_⟩
  rintro a ⟨y,ha,rfl⟩
  have w := b.read a.1 x y fun j => p.get (e (b.cells_mem y a.1 j))
  rw [← ha] at w
  have t := hz a.1
  rw [w] at t
  exact t

end

/-! ### Hyper Transfer -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}
variable {I J : Type} {c : X → I → J}
variable {d K m : ℕ}

variable [Fintype S]

theorem Oracle.spec (b : Oracle d p c) (a : f ∈ p.shows) (l : 2 ≤ d) (h : d ≤ Fintype.card S) :
    Clique V d (Fintype.card S) ∘ b.graph f = Certified c f := by
  funext z
  apply propext
  constructor
  · rintro ⟨R,r,g⟩
    have t : d ≤ R.card := by omega
    obtain ⟨x,hx,u⟩ := p.decode a R r (by
      intro v hv w hw
      obtain ⟨E,⟨⟨x,hx,he⟩,_⟩,e,f⟩ := g.pair t l hv hw
      exact ⟨x,hx,he e,he f⟩)
    subst R
    refine ⟨x,hx,fun i => ?_⟩
    have e : (b.cells x i).val ⊆ p.row x := by
      intro y a
      obtain ⟨j,_,rfl⟩ := mem_image.mp a
      exact p.inside _ _
    exact (g (b.cells x i) e).2 _ ⟨x,rfl,rfl⟩
  rintro ⟨x,hx,e⟩
  exact ⟨p.row x,p.row_card x,b.row hx e⟩

end

/-! ### Tablets -/

section
variable {I A T : Type} {d : ℕ}

abbrev Tablet (I A T : Type) (d : ℕ) := (I → Fin d → A) × (T → F₂)
abbrev Place (I T : Type) (d : ℕ) := (I × Fin d) ⊕ T
abbrev Stone (I A T : Type) (d : ℕ) := ((I × Fin d) × A) ⊕ (T × F₂)

def inscribe (x : Tablet I A T d) : Place I T d → Stone I A T d
  | .inl w => .inl (w,x.1 w.1 w.2)
  | .inr j => .inr (j,x.2 j)

theorem inscribe_glue (w : Place I T d → Stone I A T d)
    (h : ∀ i j, ∃ x, inscribe x i = w i ∧ inscribe x j = w j) :
    ∃ x, inscribe x = w := by
  choose y hy using (fun i => (h i i).imp fun _ t => t.1)
  refine ⟨⟨fun i l => (y (.inl (i,l))).1 i l,fun j => (y (.inr j)).2 j⟩,?_⟩
  funext s
  rcases s with ⟨i,l⟩ | j
  · exact hy (.inl (i,l))
  exact hy (.inr j)

def board (I A T : Type) (d : ℕ) : Panel (Tablet I A T d) (Place I T d) (Stone I A T d) where
  slot v := v.elim (fun w => .inl w.1) (fun w => .inr w.1)
  tile := inscribe
  index := by rintro x (i|j) <;> rfl
  glue := inscribe_glue

theorem read_index (i : I) (j : Fin d) :
    (board I A T d).reads (.inl (i,j)) (fun x => x.1 i j) :=
  by intro x y e; simpa [board,inscribe] using e

theorem read_bit (j : T) :
    (board I A T d).reads (.inr j) (fun x => x.2 j) :=
  by intro x y e; simpa [board,inscribe] using e

def available (I A T : Type) (d : ℕ) : Oracle d (board I A T d) Prod.fst where
  address := ⟨Sum.inl,Sum.inl_injective⟩
  read i x y h := funext fun j => read_index i j x y (h j)

end

end MonotoneClique

#print axioms MonotoneClique.Panel.indices
#print axioms MonotoneClique.Panel.inj
#print axioms MonotoneClique.Panel.const
#print axioms MonotoneClique.Refines.reads
#print axioms MonotoneClique.Refines.shows
#print axioms MonotoneClique.decide_same
#print axioms MonotoneClique.Panel.gate
#print axioms MonotoneClique.Display.more
#print axioms MonotoneClique.Run.display
#print axioms MonotoneClique.Makes.shown
#print axioms MonotoneClique.Panel.row_card
#print axioms MonotoneClique.Panel.at_slot
#print axioms MonotoneClique.Panel.inside
#print axioms MonotoneClique.Panel.get
#print axioms MonotoneClique.Panel.decode
#print axioms MonotoneClique.Oracle.cells_mem
#print axioms MonotoneClique.Oracle.recover
#print axioms MonotoneClique.Oracle.unique
#print axioms MonotoneClique.Oracle.literal
#print axioms MonotoneClique.Oracle.row
#print axioms MonotoneClique.Oracle.spec
#print axioms MonotoneClique.inscribe_glue
#print axioms MonotoneClique.read_index
#print axioms MonotoneClique.read_bit
