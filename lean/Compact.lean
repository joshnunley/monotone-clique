import CopyGadgets
import Coloring
import Grouping

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Color Anchor -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}
variable {r : Batches M I D} {b d : Code M G} {x y : X}
    {v u : Rack V M H D G A} {R : Finset (Rack V M H D G A)}
    {E : Edge (Rack V M H D G A) 2}
variable {z : Bit (TestKey M G I A)}
    [Fintype S] [Fintype I] [Fintype H]

variable {C : Type} [Fintype C] {a : D → C}

def tint (a : D → C) (v : Rack V M H D G A) : Option (Fin 2 × C) :=
  v.elim (fun _ => none) (Sum.elim (fun _ => none) (fun v => some (v.1,a v.2.1)))

theorem Batches.allowed.hue [Nonempty I] (u : r.allowed p c f z R) (t : r.colored a)
    (size : R.card = Fintype.card (Loc S H I))
    (en : 2 * Fintype.card C < Fintype.card H) : ∃ v ∈ R, ∃ m, tagged v m := by
  by_contra! no
  have j : Set.InjOn (tint a) (R:Set (Rack V M H D G A)) := by
    rintro (⟨m,v⟩|⟨m,v⟩|⟨s,i,g,w⟩) h (⟨n,w'⟩|⟨n,w'⟩|⟨s',i',g',w'⟩) h' eq
    all_goals first | exact (no _ h _ (.inl ⟨_,rfl⟩)).elim
                    | exact (no _ h _ (.inr ⟨_,rfl⟩)).elim
                    | exact (no _ h' _ (.inl ⟨_,rfl⟩)).elim
                    | exact (no _ h' _ (.inr ⟨_,rfl⟩)).elim
                    | skip
    change some (s,a i) = some (s',a i') at eq
    obtain ⟨rfl,x⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨b,y,_,l,e⟩ := u.1 _ h _ h'
    obtain ⟨k,rfl,rfl,rfl⟩ := r.signal.mp l
    obtain ⟨k',rfl,t',rfl⟩ := r.signal.mp e
    have y := t b.1 s x
    subst k'
    rw [← t']
  have e := (card_image_of_injOn j).symm.le.trans (card_le_univ _)
  rw [size] at e
  simp only [Loc,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at e
  have := Fintype.card_pos (α:=I)
  omega

variable [Nonempty I]
theorem Batches.pack (r : Batches M I D) (g : r.colored a) (h : f ∈ p.shows)
    (read : ∀ i s, ∃ j, p.reads j (fun x => c x i s))
    (en : 2 * Fintype.card C < Fintype.card H) (l : 2 ≤ Fintype.card (Loc S H I)) :
    Projects query (copies (Code M G) (Certified c f)) entry
      (Clique (Rack V M H D G A) 2 (Fintype.card (Loc S H I))) := by
  refine ⟨r.graph p c f,?_,r.wire f⟩
  funext z
  apply propext
  refine ⟨?_,fun y => r.enough y⟩
  rintro ⟨R,t,e⟩
  have u := Batches.down e (by omega)
  obtain ⟨v,b,m,g⟩ := u.hue g t en
  exact u.unpack t b g h read


def packCost (v m d g a i l : ℕ) := m*(i*(v+1)^l+(2*(16*i)+1))+2*d*g*a

variable [Fintype D] [Fintype V] [Fintype M] [Fintype G] [Fintype A] [Fintype W] {s t K l : ℕ}

theorem pack_reduction (b : r.colored a) (h : Makes p.shows f s t)
    (read : ∀ i s, ∃ j, p.reads j (fun x => c x i s))
    (co : Fintype.card C = 16*Fintype.card I)
    (units : Fintype.card S+s ≤ Fintype.card I*l)
    (z : 36*Fintype.card I ≤ K)
    (n : packCost (Fintype.card V+4*s) (Fintype.card M) (Fintype.card D) (Fintype.card G)
      (Fintype.card A) (Fintype.card I) l + K ≤ Fintype.card W) :
    Projects query (copies (Code M G) (Certified c f)) entry (Clique W 2 K) := by
  obtain ⟨T,U,it,iu,g,⟨a'⟩,w,_,o,j⟩ := h.shown Set.Subset.rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (I × Fin l) by rw [Fintype.card_prod,Fintype.card_fin];omega)
  let L := Fin (2*Fintype.card C+1)
  have u : 2 * Fintype.card C < Fintype.card L := by
    unfold L
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  have v : 2 ≤ Fintype.card (Loc I L I) := by
    simp only [Loc,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := Fintype.card_pos (α:=I)
    omega
  have q (i : I) (s : Fin 2) : ∃ j, (g.chunks e).reads j (fun x => c x i s) := by
    obtain ⟨_,d⟩ := read i s
    exact ⟨_,Panel.chunk_reads e (a'.reads d)⟩
  have w' : f ∈ (g.chunks e).shows := by
    obtain ⟨i,h⟩ := w
    exact ⟨_,Panel.chunk_reads e h⟩
  refine (r.pack b w' q u v).trans (pad_reduction v (by decide) ?_ ?_)
  · simp only [Loc,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := Fintype.card_pos (α:=I)
    omega
  apply le_trans _ n
  refine le_trans (Nat.add_le_add_right ?_ _) (Nat.add_le_add_left (Nat.sub_le _ _) _)
  simp only [Rack,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_option,co,packCost]
  rw [← add_assoc,← mul_add]
  simp only [mul_assoc]
  gcongr

end

end MonotoneClique

#print axioms MonotoneClique.Batches.allowed.hue
#print axioms MonotoneClique.Batches.pack
#print axioms MonotoneClique.pack_reduction
