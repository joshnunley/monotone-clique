import Labels
import Certificates
import Verifier
import WideCircuits

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Reductions -/

section
variable {X Y Z I J L : Type} {v : I → Bit X} {w : J → Bit Y}
    {u : L → Bit Z} {f : Bit X} {g : Bit Y} {h : Bit Z} {k s r m : ℕ}

def Projects (v : I → Bit X) (f : Bit X) (w : J → Bit Y) (g : Bit Y) :=
  ∃ φ : X → Y, g ∘ φ = f ∧ ∀ j, w j ∘ φ ∈ source v

theorem Projects.trans (a : Projects v f w g) (b : Projects w g u h) :
    Projects v f u h := by
  obtain ⟨φ,rfl,e⟩ := a
  obtain ⟨ψ,rfl,l⟩ := b
  refine ⟨ψ ∘ φ,rfl,fun i => ?_⟩
  change (u i ∘ ψ) ∘ φ ∈ _
  rcases l i with ⟨j,d⟩|d
  · rw [← d]
    exact e j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at d
  rcases d with d|d
  · rw [d]
    exact source.true_mem _
  rw [d]
  exact source.false_mem _

end

/-! ### Make Graph -/

section
variable {X S V T W U Y D : Type} {p : Panel X S V} {q : Panel X T W}
    {u : Panel X U Y} {A B : Pool X} {f g : Bit X} {s t : ℕ}
variable {I J : Type} {c : X → I → J}
variable {d K m : ℕ}

theorem pad_reduction {V W : Type} [Fintype V] [Fintype W] {k n : ℕ}
    (l : d ≤ k) (dp : 0 < d) (kn : k ≤ n)
    (room : Fintype.card V + (n-k) ≤ Fintype.card W) :
    Projects entry (Clique V d k) entry (Clique W d n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card W by omega)
  have c : n-k ≤ (univ \ univ.map e).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ]
    omega
  obtain ⟨P,_,a,b⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) c
  have f : Disjoint (univ.map e) P := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (a j)).2 i
  have j : Clique W d n ∘ pad e P = Clique V d k := by
    rw [show n = k+P.card by omega]
    exact funext fun _ => propext ⟨MonotoneClique.pad_down l dp,pad_up f⟩
  exact ⟨_,j,pad_wire _ _⟩

variable [Fintype S] [Fintype V] [Fintype W]

theorem oracle_reduction
    (b : Oracle d p c) (r : Makes p.shows f m t)
    (u : 2 ≤ d) (l : d ≤ Fintype.card S) (rows : Fintype.card S + m ≤ K)
    (size : Fintype.card V + 4*m + K ≤ Fintype.card W) :
    Projects query (Certified c f) entry (Clique W d K) := by
  obtain ⟨T,U,it,iu,g,⟨a⟩,w,v,o,j⟩ := r.shown Set.Subset.rfl
  refine Projects.trans (w:=entry) (g:=Clique U d (Fintype.card T)) ?_
    (pad_reduction (l.trans v) (by omega) (o.trans rows) (by omega))
  exact ⟨_,(b.move a).spec w u (l.trans v),(b.move a).literal (by omega) _⟩

end

/-! ### Clique Transfer -/

section
variable {F I W : Type} [Field F] [Algebra F₂ F] [Fintype F]
    [Fintype I] [Fintype W] {k n s K l h r t δ j : ℕ}
variable [CharP F 2]

theorem certificate_reduction (e : Module.Basis (Address δ l) F₂ F) (g : I ↪ Symbol δ l)
    (many : 2^(h+3) ≤ Fintype.card F) (rows : Fintype.card I ≤ 2^h)
    (bound : 2*Fintype.card I+r ≤ 2^(h+2)) (d : Fin (2*Fintype.card I+r) → F) (b : Fin r → F)
    (z : 0 < Fintype.card I) (arity : 2 ≤ δ) (u : slots δ (Fintype.card I) r h l ≤ K)
    (v : room δ (Fintype.card I) r h l + K ≤ Fintype.card W)
    : Projects query (Feasible (labels (Fintype.card I) r (encode e g) d) b) entry (Clique W δ K) := by
  have := Fintype.card_pos_iff.mp z
  have : Nonempty (Fin δ) := ⟨⟨0,by omega⟩⟩
  rw [← certificate_spec e]
  have check := quick_verifier many rows bound d b e (Panel.fixed (board I (Chunk l)
    (Fin (2*Fintype.card I) × Address δ l) δ)) (encode_lights e g) (proposal_lights e)
  simp only [address_card] at check
  have j : δ ≤ Fintype.card I * δ := Nat.le_mul_of_pos_left _ z
  refine oracle_reduction (available _ _ _ _) check arity ?_ ?_ ?_
  · simp only [Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · simpa only [slots,Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul] using u
  simpa only [room,Stone,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,two_mul,
    chunk_card,show Fintype.card F₂ = 2 from ZMod.card _] using v

end

/-! ### Wide Scale -/

section
variable {W : Type} [Fintype W] {δ j k n K l s : ℕ}

theorem list_hard {I J F : Type} [Field F] [Fintype F] [Fintype I] [Fintype J] [Nonempty J]
    {r t : ℕ}
    (p : 2 ≤ k) (u : Fintype.card I = 2^14*k) (w : r = 2^10*k)
    (v : 2^60*k ≤ Fintype.card J) (tq : 2^60*t ≤ Fintype.card J)
    (f : Fintype.card F = Fintype.card J ^ 2)
    (φ : F →+ F₂) (hφ : ∃ z, φ z = 1) {a : I × J → F} (ha : Function.Injective a) :
    ∃ d b, (∀ s, WideCoins query (Feasible (labels (Fintype.card I) r a d) b) s t → 2^k < s) ∧
      (∀ s, WideCoins query (Generated (labels (Fintype.card I) r a d) b) s t → 2^k < s) := by
  let R := 2^36*max k t
  have w1 : 2^36*k ≤ R := by unfold R; omega
  have w2 : R*2^24 ≤ Fintype.card J := by unfold R; omega
  obtain ⟨d,b,_,_,_,_,_,_,x,y,z,pos,neg⟩ :=
    (labels_free _ _ ha).test_at w1 w2 (scale_lists p u w v f) (fieldParity r φ hφ)
  have q : 2^35*(k+t) ≤ R := by unfold R; omega
  exact ⟨d,b,fun _ => z.wide_hard q pos (fun i h => neg i (feasible_implies h)),
    fun _ => z.wide_hard q (fun j => feasible_implies (pos j)) neg⟩

theorem wide_scale {t : ℕ} (p : 0 < j) (ar : 2 ≤ δ) (digits : j+60 ≤ δ*l)
    (m : required δ j l ≤ K) (n : allowance δ j l + K ≤ Fintype.card W)
    (tq : 2^60*t ≤ 2^(δ*l)) (c : WideCoins entry (Clique W δ K) s t) : 2^(2^j) < s := by
  obtain ⟨E,fE,addr,fE',ch,⟨e⟩,f⟩ := scalar_exists δ l (by omega)
  let I := Fin (2^14*2^j)
  have u : Fintype.card I = 2^14*2^j := Fintype.card_fin _
  have a : Fintype.card I = 2^(j+14) := by rw [u,pow_add 2 j 14,mul_comm]
  have b : 2 ≤ 2^j := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) p)
  have v : 2^60*2^j ≤ Fintype.card (Symbol δ l) := by
    rw [symbol_count,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have many : 2^(j+14+3) ≤ Fintype.card E := by
    rw [f,symbol_count,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨φ,hφ⟩ := basis_vector e (by rw [address_card,mul_assoc]; omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Symbol δ l) by norm_num only at u v; omega)
  rw [← symbol_count] at tq
  obtain ⟨y,b',H,_⟩ := list_hard b u (r:=2^10*2^j) rfl v tq f φ hφ (encode_inj e g)
  suffices h : Projects query (Feasible (labels (Fintype.card I) (2^10*2^j) (encode e g) y) b') entry (Clique W δ K) by
    obtain ⟨ψ,w,z⟩ := h
    apply H s
    rw [← w]
    exact c.project ψ z
  refine certificate_reduction e g many a.le ?_ y b' (by rw [u]; positivity) ar ?_ ?_
  · rw [pow_add 2 (j+14) 2,← a,u]
    norm_num
    omega
  · rw [u]
    exact m
  rw [u]
  exact n

end

end MonotoneClique

#print axioms MonotoneClique.Projects.trans
#print axioms MonotoneClique.pad_reduction
#print axioms MonotoneClique.oracle_reduction
#print axioms MonotoneClique.certificate_reduction
#print axioms MonotoneClique.list_hard
#print axioms MonotoneClique.wide_scale
