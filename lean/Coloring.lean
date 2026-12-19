import Matchings

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Colored -/

section
variable {D M I J C : Type} [Fintype D] [Fintype M] [Fintype I] [Fintype J] [Fintype C]
    [Nonempty C] [Nonempty I] [Nonempty J]

def Batches.colored (r : Batches M I D) (a : D → C) :=
  ∀ m s, Function.Injective (fun i => a (r.port m s i))

def Batches.hit (r : Batches M J D) (m : M) (j : J) (a : D → C) (p : Fin 2 × J) :=
  j ≠ p.2 ∧ a (r.port m p.1 j) = a (r.port m p.1 p.2)

def Batches.clean (r : Batches M J D) (a : D → C) (m : M) :=
  univ.filter fun j => ¬∃ p ∈ univ, r.hit m j a p

omit [Fintype I] [Fintype M] [Fintype J] [Nonempty J] [Nonempty I] in
theorem Batches.hit_rate (r : Batches M J D) (m : M) (j : J) (p : Fin 2 × J) :
    prob (fun a : D → C => r.hit m j a p) ≤ (Fintype.card C:ℝ)⁻¹ := by
  unfold prob
  rw [← avg_resample (r.port m p.1 j)]
  apply avg_upper
  intro a
  have h := avg_point (a (r.port m p.1 p.2))
  refine le_trans ?_ h.le
  apply avg_mono
  intro z
  apply flag_mono
  rintro ⟨u,t⟩
  have e := (r.port m p.1).injective.ne u.symm
  simpa [Function.update_of_ne e] using t

omit [Fintype I] [Fintype M] [Nonempty I] in
theorem Batches.clean_count (r : Batches M J D) (w : 8 * Fintype.card J = Fintype.card C)
    (m : M) : 3/4 * (Fintype.card J:ℝ) ≤ avg (fun a : D → C => ((r.clean a m).card:ℝ)) := by
  have one (j : J) : 3/4 ≤ avg (fun a : D → C => flag (¬∃ p ∈ univ, r.hit m j a p)) := by
    have h := (avg_union univ (fun (a : D → C) p => r.hit m j a p)).trans
      (sum_le_sum (fun p _ => r.hit_rate (C:=C) m j p))
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,← w] at h
    push_cast at h
    have b : 2*(Fintype.card J:ℝ)*(8*(Fintype.card J:ℝ))⁻¹ = 1/4 := by
      have : 0 < (Fintype.card J:ℝ) := by positivity
      field_simp
      ring
    rw [b] at h
    have v : 1 ≤ avg (fun a : D → C => flag (∃ p ∈ univ, r.hit m j a p)) +
        avg (fun a : D → C => flag (¬∃ p ∈ univ, r.hit m j a p)) := by
      rw [← avg_add]
      apply avg_lower
      intro a
      by_cases z : ∃ p ∈ univ, r.hit m j a p
      · rw [flag_yes z];exact le_add_of_nonneg_right (flag_nn _)
      rw [flag_yes z];exact le_add_of_nonneg_left (flag_nn _)
    linarith
  have t := sum_le_sum (s:=univ) (fun j _ => one j)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,← avg_sum] at t
  simp only [count_flags] at t
  refine t.trans_eq ?_
  congr 1
  funext a
  congr 2
  ext
  simp [clean]

omit [Nonempty I] in
theorem Batches.color_many (r : Batches M J D) (u : 2*Fintype.card I = Fintype.card J)
    (w : 8 * Fintype.card J = Fintype.card C) :
    ∃ (N : Type) (_ : Fintype N) (r' : Batches N I D) (a : D → C),
      r'.colored a ∧ Fintype.card M ≤ 2*Fintype.card N ∧ Fintype.card N ≤ Fintype.card M := by
  obtain ⟨a,h⟩ := avg_reached (fun a : D → C => ∑ m, ((r.clean a m).card:ℝ))
  rw [avg_sum] at h
  have l := (sum_le_sum (s:=univ) (fun m _ => r.clean_count w m)).trans h
  rw [sum_const,card_univ,nsmul_eq_mul,← u] at l
  push_cast at l
  let Z := univ.filter fun m => Fintype.card I ≤ (r.clean a m).card
  have m (b : M) : ((r.clean a b).card:ℝ) ≤ Fintype.card I + flag (b ∈ Z) * Fintype.card I := by
    by_cases t : b ∈ Z
    · rw [flag_yes t,one_mul,← two_mul]
      exact_mod_cast (card_le_univ _).trans_eq u.symm
    rw [flag_no t,zero_mul,add_zero]
    exact_mod_cast le_of_not_ge fun v => t (mem_filter.mpr ⟨mem_univ _,v⟩)
  have t := l.trans (sum_le_sum (s:=univ) (fun b _ => m b))
  have eq : (∑ b, flag (b ∈ Z)) = (Z.card:ℝ) := by
    rw [count_flags]
    congr 2
    ext
    simp
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,eq] at t
  have v : (Fintype.card M:ℝ) ≤ 2*Z.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card I:ℝ) by rw [Nat.cast_pos];have := Fintype.card_pos (α:=J);omega)
    linarith
  have e (b : Z) : Nonempty (I ↪ (r.clean a b.val)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe];exact (mem_filter.mp b.property).2)
  let g := fun b => (e b).some
  let f := fun b => (g b).trans (Function.Embedding.subtype _)
  let r' : Batches Z I D := ⟨fun b s => (f b).trans (r.port b.val s),fun b c i j y =>
    Subtype.ext (r.induced b.val c.val (f b i) (fun s => f c (j s)) y)⟩
  refine ⟨Z,inferInstance,r',a,?_,by rw [Fintype.card_coe]; exact_mod_cast v,
    by rw [Fintype.card_coe];exact card_le_univ _⟩
  intro b s i j y
  apply (f b).injective
  by_contra u'
  have l := ((g b) i).property
  simp only [clean,mem_filter] at l
  exact l.2 ⟨(s,f b j),mem_univ _,u',y⟩

end

end MonotoneClique

#print axioms MonotoneClique.Batches.hit_rate
#print axioms MonotoneClique.Batches.clean_count
#print axioms MonotoneClique.Batches.color_many
