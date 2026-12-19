import Packing

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Panel Group -/

section
variable {X V S T B : Type} {p : Panel X S V} {f : X → ℝ}
    (q : S ↪ T × B)

def Panel.chunkTile (p : Panel X S V) (x : X) (t : T) : T × (B → Option V) :=
  (t,fun b => fetch q (p.tile x) (t,b))

theorem Panel.chunk_read (s : S) (x : X) :
    (p.chunkTile q x (q s).1).2 (q s).2 = some (p.tile x s) :=
  fetch_hit q (p.tile x) s

def Panel.chunks (p : Panel X S V) : Panel X T (T × (B → Option V)) where
  slot := Prod.fst
  tile := p.chunkTile q
  index _ _ := rfl
  glue w h := by
    choose y e r using h
    let z (i : S) := p.tile (y (q i).1 (q i).1) i
    have a (i : S) (x : X) (u : p.chunkTile q x (q i).1 = w (q i).1) :
        p.tile x i = z i := by
      apply Option.some.inj
      unfold z
      rw [← Panel.chunk_read q,← Panel.chunk_read q,u,e]
    obtain ⟨x,t⟩ := p.glue z (fun i j =>
      ⟨_,a i _ (e _ (q j).1),a j _ (r (q i).1 _)⟩)
    refine ⟨x,funext fun i => ?_⟩
    rw [← e i i]
    refine Prod.ext rfl ?_
    funext b
    change fetch q (p.tile x) (i,b) = fetch q (p.tile (y i i)) (i,b)
    by_cases v : ∃ s, q s = (i,b)
    · obtain ⟨s,j⟩ := v
      rw [← j,fetch_hit,fetch_hit,t]
      exact congrArg some (a s _ (by rw [j];exact e i i)).symm
    rw [fetch_miss q _ _ v,fetch_miss q _ _ v]

theorem Panel.chunk_reads {U : Type} {g : X → U} {i : S} (u : p.reads i g) :
    (p.chunks q).reads (q i).1 g := by
  intro x y e
  apply u
  apply Option.some.inj
  change p.chunkTile q x _ = p.chunkTile q y _ at e
  rw [← Panel.chunk_read q,← Panel.chunk_read q,e]

end

end MonotoneClique

#print axioms MonotoneClique.Panel.chunk_read
#print axioms MonotoneClique.Panel.chunk_reads
