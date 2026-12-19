import Capacity
import DirectSum

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Capacity Packing -/

section
variable {V E X Y : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {R k : ℕ}
    {G : Bit (Bit E)} {φ : Bit V → Bit E}

variable {I : Type} {f : Bit (Bit V)}

theorem Test.tree_of_disjunction (p : Test x y R k)
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i))
    (ψ : Bit (I × V) → Bit E) (u : G ∘ ψ = copies I f)
    (w : ∀ e, query e ∘ ψ ∈ source query) (J : Finset I)
    (a : Bit (I × V)) (failure : ¬copies I f a) (fresh : ∀ i ∈ J, ∀ v, ¬a (i,v)) :
    TestTree G (k*R) (ψ a) J.card := by
  induction J using Finset.induction_on generalizing a with
  | empty => exact .stop _
  | @insert i J n ih =>
    rw [card_insert_of_notMem n]
    have eq : changeAt a i ⊥ = a := by
      ext ⟨j,v⟩
      by_cases e : j = i
      · subst j
        simp [changeAt,fresh _ (mem_insert_self _ _) _]
      simp [changeAt,e]
    have yes (j) : copies I f (changeAt a i (y j)) := by
      refine ⟨i,?_⟩
      simpa [changeAt] using pos j
    have no (r) : ¬copies I f (changeAt a i (x r)) := by
      rintro ⟨j,e⟩
      by_cases l : j = i
      · subst j
        exact neg _ (by simpa [changeAt] using e)
      exact failure ⟨j,by simpa [changeAt,l] using e⟩
    refine .more (φ:=ψ ∘ changeAt a i) p le_rfl
      (fun e => change_wire a i _ (w e)) (by simp [eq]) ?_ ?_ ?_
    · exact fun r => mt (Eq.mp (congrFun u _)) (no r)
    · exact fun j => Eq.mpr (congrFun u _) (yes j)
    intro r
    refine ih _ (no r) ?_
    intro m h v
    have b : m ≠ i := by rintro rfl; contradiction
    simpa [changeAt,b] using fresh m (mem_insert_of_mem h) v

theorem Test.tree [Fintype I] (p : Test x y R k) (pos : ∀ j, f (y j))
    (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (b : Projects query (copies I f) query G) : TestTree G (k*R) ⊥ (Fintype.card I) := by
  obtain ⟨ψ,u,w⟩ := b
  have z := p.tree_of_disjunction pos neg ψ u w univ ⊥
    (fun ⟨_,h⟩ => empty h) (by simp)
  rw [card_univ] at z
  suffices ∀ {v : Bit E} {s}, TestTree G (k*R) v s → TestTree G (k*R) ⊥ s from this z
  intro v s h
  cases h with
  | stop => exact .stop _
  | more q e f _ n g t => exact .more q e f bot_le n g t

end

end MonotoneClique

#print axioms MonotoneClique.Test.tree_of_disjunction
#print axioms MonotoneClique.Test.tree
