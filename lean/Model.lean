import Mathlib.Data.Set.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Gates -/

section
/-! An acyclic Boolean circuit is specified by a sequence of available signals.
Both resources count gates. A NOT spends one unit of each. -/

abbrev Bit (X : Type) := X → Prop
abbrev Pool (X : Type) := Set (Bit X)

inductive Run {X : Type} (A : Pool X) : Pool X → ℕ → ℕ → Prop where
  | start : Run A A 0 0
  | conj {B s t f g} : Run A B s t → f ∈ B → g ∈ B →
      Run A (insert (fun x => f x ∧ g x) B) (s+1) t
  | disj {B s t f g} : Run A B s t → f ∈ B → g ∈ B →
      Run A (insert (fun x => f x ∨ g x) B) (s+1) t
  | inv {B s t f} : Run A B s t → f ∈ B →
      Run A (insert (fun x => ¬f x) B) (s+1) (t+1)

variable {X Y I : Type} {A B C D : Pool X} {f g : Bit X} {s t m n : ℕ}

/-- The budgeted version permits unused signals and slack. -/
def Builds (A B : Pool X) (s t : ℕ) : Prop :=
  ∃ D a b, Run A D a b ∧ B ⊆ D ∧ a ≤ s ∧ b ≤ t

def Makes (A : Pool X) (f : Bit X) (s t : ℕ) := Builds A {f} s t

def source (v : I → Bit X) : Pool X := Set.range v ∪ {fun _ => True, fun _ => False}

def Circuit (v : I → Bit X) (f : Bit X) (s t : ℕ) := Makes (source v) f s t

theorem Run.contains (h : Run A B s t) : A ⊆ B := by
  induction h with
  | start => exact Set.Subset.rfl
  | conj _ _ _ ih | disj _ _ _ ih | inv _ _ ih =>
    exact Set.Subset.trans ih (Set.subset_insert _ _)

theorem Run.extend (h : Run A B s t) (p : Run C D m n) (e : A ⊆ D) :
    ∃ U, Run C U (m+s) (n+t) ∧ B ⊆ U ∧ D ⊆ U := by
  induction h with
  | start => exact ⟨_,p,e,Set.Subset.rfl⟩
  | conj _ hf hg ih =>
    obtain ⟨U,hU,hb,hd⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨_, hU.conj (hb hf) (hb hg), Set.insert_subset_insert hb,
      Set.Subset.trans hd (Set.subset_insert _ _)⟩
  | disj _ hf hg ih =>
    obtain ⟨U,hU,hb,hd⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨_, hU.disj (hb hf) (hb hg), Set.insert_subset_insert hb,
      Set.Subset.trans hd (Set.subset_insert _ _)⟩
  | inv _ hf ih =>
    obtain ⟨U,hU,hb,hd⟩ := ih
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨_, hU.inv (hb hf), Set.insert_subset_insert hb,
      Set.Subset.trans hd (Set.subset_insert _ _)⟩

theorem Builds.free (h : B ⊆ A) : Builds A B 0 0 :=
  ⟨_,_,_,.start,h,le_rfl,le_rfl⟩

theorem Builds.weaken (h : Builds A B s t) (hs : s ≤ m) (ht : t ≤ n) : Builds A B m n := by
  obtain ⟨D,a,b,r,u,v,w⟩ := h
  exact ⟨_,_,_,r,u,v.trans hs,w.trans ht⟩

theorem Builds.use (h : Builds A B s t) (e : C ⊆ B) : Builds A C s t := by
  obtain ⟨D,a,b,r,u,v,w⟩ := h
  exact ⟨_,_,_,r,Set.Subset.trans e u,v,w⟩

theorem Builds.keep (h : Builds A B s t) : Builds A (A ∪ B) s t := by
  obtain ⟨D,a,b,r,u,v,w⟩ := h
  exact ⟨_,_,_,r,Set.union_subset r.contains u,v,w⟩

theorem Builds.next (h : Builds A B s t) (k : Builds B C m n) :
    Builds A C (s+m) (t+n) := by
  obtain ⟨D,a,b,r,u,v,w⟩ := h
  obtain ⟨D',a',b',r',u',v',w'⟩ := k
  obtain ⟨U,hu,hc,_⟩ := r'.extend r u
  exact ⟨_,_,_,hu,Set.Subset.trans u' hc,Nat.add_le_add v v',Nat.add_le_add w w'⟩

theorem Builds.assumeMore (h : Builds A B s t) (e : A ⊆ C) : Builds C B s t := by
  simpa using (Builds.free e).next h

theorem Builds.both (h : Builds A B s t) (k : Builds A C m n) :
    Builds A (B ∪ C) (s+m) (t+n) :=
  (h.keep.next (k.assumeMore Set.subset_union_left).keep).use
    (Set.union_subset_union (Set.subset_union_right) Set.Subset.rfl)

theorem Makes.free (h : f ∈ A) : Makes A f 0 0 :=
  Builds.free (Set.singleton_subset_iff.mpr h)

theorem Builds.get (h : Builds A B s t) (e : f ∈ B) : Makes A f s t :=
  h.use (Set.singleton_subset_iff.mpr e)

end

/-! ### Wiring -/

section
variable {X Y I : Type} {A B C D : Pool X} {f g : Bit X} {s t m n : ℕ}

theorem Makes.weaken (h : Makes A f s t) (hs : s ≤ m) (ht : t ≤ n) : Makes A f m n :=
  Builds.weaken h hs ht

theorem Makes.assumeMore (h : Makes A f s t) (e : A ⊆ B) : Makes B f s t :=
  Builds.assumeMore h e

theorem Makes.after (h : Makes B f s t) (k : Builds A B m n) : Makes A f (m+s) (n+t) :=
  k.next h

theorem Makes.replace (h : Makes A f s t) (e : ∀ x, f x ↔ g x) : Makes A g s t :=
  (funext fun x => propext (e x) : f = g) ▸ h

theorem Makes.and (h : Makes A f s t) (k : Makes A g m n) :
    Makes A (fun x => f x ∧ g x) (s+m+1) (t+n) := by
  obtain ⟨D,a,b,hD,u,v,w⟩ := Builds.both h k
  have r := hD.conj (f:=f) (g:=g) (u (by simp)) (u (by simp))
  exact ⟨_,_,_,r,by simp,Nat.succ_le_succ v,w⟩

theorem Makes.or (h : Makes A f s t) (k : Makes A g m n) :
    Makes A (fun x => f x ∨ g x) (s+m+1) (t+n) := by
  obtain ⟨D,a,b,hD,u,v,w⟩ := Builds.both h k
  have r := hD.disj (f:=f) (g:=g) (u (by simp)) (u (by simp))
  exact ⟨_,_,_,r,by simp,Nat.succ_le_succ v,w⟩

theorem Makes.not (h : Makes A f s t) : Makes A (fun x => ¬ f x) (s+1) (t+1) := by
  obtain ⟨D,a,b,hD,u,v,w⟩ := h
  have r := hD.inv (f:=f) (u (by simp))
  exact ⟨_,_,_,r,by simp,Nat.succ_le_succ v,Nat.succ_le_succ w⟩

theorem Run.pull (h : Run A B s t) (p : Y → X) :
    Run ((fun f => f ∘ p) '' A) ((fun f => f ∘ p) '' B) s t := by
  induction h with
  | start => exact .start
  | conj _ hf hg ih =>
    rw [Set.image_insert_eq]
    exact ih.conj (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
  | disj _ hf hg ih =>
    rw [Set.image_insert_eq]
    exact ih.disj (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
  | inv _ hf ih =>
    rw [Set.image_insert_eq]
    exact ih.inv (Set.mem_image_of_mem _ hf)

theorem Makes.pull (h : Makes A f s t) {P : Pool Y} (p : Y → X)
    (hp : ∀ f ∈ A, f ∘ p ∈ P) : Makes P (f ∘ p) s t := by
  obtain ⟨D,a,b,r,u,v,w⟩ := h
  refine Builds.assumeMore ⟨_,_,_,r.pull p,?_,v,w⟩ ?_
  · exact Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ (u (by simp : f ∈ ({f} : Pool X))))
  · rintro z ⟨g,hg,rfl⟩
    exact hp g hg

theorem source.true_mem (v : I → Bit X) : (fun _ => True) ∈ source v := by
  simp [source]

theorem source.false_mem (v : I → Bit X) : (fun _ => False) ∈ source v := by
  simp [source]

theorem source.var_mem (v : I → Bit X) (i : I) : v i ∈ source v :=
  Or.inl ⟨i,rfl⟩

theorem Circuit.project {J : Type} {v : I → Bit X} {w : J → Bit Y}
    (h : Circuit v f s t) (p : Y → X) (hp : ∀ i, v i ∘ p ∈ source w) :
    Circuit w (f ∘ p) s t := by
  apply Makes.pull h p
  rintro a (⟨i,rfl⟩ | e)
  · exact hp i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
  rcases e with rfl|rfl
  · exact source.true_mem w
  · exact source.false_mem w

end

/-! ### Averages -/

section
variable {X Y I : Type} [Fintype X] [Fintype Y]

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := if_pos h

@[simp] theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h

theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> simp

theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> simp

theorem flag_mono {p q : Prop} (e : p → q) : flag p ≤ flag q := by
  by_cases h : p
  · rw [flag_yes h,flag_yes (e h)]
  rw [flag_no h]
  exact flag_nn q

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [h]

theorem flag_or (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases h : p
  · simpa [h] using flag_nn q
  simp [h]

theorem flag_exists {E : Finset I} {p : I → Prop} :
    flag (∃ i ∈ E, p i) ≤ ∑ i ∈ E, flag (p i) := by
  by_cases h : ∃ i ∈ E, p i
  · rw [flag_yes h]
    obtain ⟨i,hi,he⟩ := h
    exact (flag_yes he).symm.le.trans
      (single_le_sum (f:=fun i => flag (p i)) (fun _ _ => flag_nn _) hi)
  rw [flag_no h]
  exact sum_nonneg fun _ _ => flag_nn _

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem avg_mono {f g : X → ℝ} (e : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => e x) (by positivity)

theorem avg_nn {f : X → ℝ} (e : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => e x) (by positivity)

theorem avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : X → ℝ) : avg (fun x => c*f x) = c*avg f := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_sum (s : Finset I) (f : X → I → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x => f x i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_swap (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem avg_iso (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (he : ∀ x, f x = g (e x)) :
    avg f = avg g := by
  rw [avg,avg,Fintype.sum_equiv e f g he,Fintype.card_congr e]

theorem avg_pair (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,← sum_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [div_div, mul_comm (Fintype.card Y : ℝ)]

theorem avg_union (s : Finset I) (p : X → I → Prop) :
    avg (fun x => flag (∃ i ∈ s, p x i)) ≤ ∑ i ∈ s, avg (fun x => flag (p x i)) :=
  (avg_mono (g:=fun x => ∑ i ∈ s, flag (p x i)) fun _ => flag_exists).trans_eq
    (avg_sum s fun x i => flag (p x i))

variable [Nonempty X]

@[simp] theorem avg_const (c : ℝ) : avg (fun _ : X => c) = c := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast Fintype.card_pos.ne'

theorem avg_upper {f : X → ℝ} {c : ℝ} (e : ∀ x, f x ≤ c) : avg f ≤ c :=
  (avg_mono (g:=fun _ => c) e).trans_eq (avg_const c)

theorem avg_lower {f : X → ℝ} {c : ℝ} (e : ∀ x, c ≤ f x) : c ≤ avg f :=
  (avg_const (X:=X) c).symm.le.trans (avg_mono e)

theorem avg_reached (f : X → ℝ) : ∃ x, avg f ≤ f x := by
  obtain ⟨x,_,e⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,avg_upper fun z => e z (mem_univ _)⟩

end

/-! ### Coins -/

section
variable {X Y I K Z B : Type} [Fintype K] {s t : ℕ}

structure Coin (K : Type) [Fintype K] where
  weight : K → ℝ
  pos : ∀ k, 0 ≤ weight k
  norm : ∑ k, weight k = 1

def Coin.mean (c : Coin K) (v : K → ℝ) := ∑ k, c.weight k * v k

variable (c : Coin K)

theorem Coin.le {v w : K → ℝ} (l : ∀ k, v k ≤ w k) : c.mean v ≤ c.mean w :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (l k) (c.pos k)

@[simp] theorem Coin.const (a : ℝ) : c.mean (fun _ => a) = a := by
  rw [mean,← sum_mul,c.norm,one_mul]

theorem Coin.avg [Fintype X] (v : K → X → ℝ) :
    c.mean (fun k => MonotoneClique.avg (v k)) =
      MonotoneClique.avg (fun x => c.mean (fun k => v k x)) := by
  simp only [mean,MonotoneClique.avg,← mul_div_assoc,← sum_div,Finset.mul_sum]
  rw [sum_comm]

theorem Coin.add (v w : K → ℝ) :
    c.mean (fun k => v k + w k) = c.mean v + c.mean w := by
  simp only [mean,mul_add,sum_add_distrib]

theorem Coin.sub (v w : K → ℝ) :
    c.mean (fun k => v k - w k) = c.mean v - c.mean w := by
  simp only [mean,mul_sub,sum_sub_distrib]

def Good (c : Coin K) (v : K → Bit X) (f : Bit X) :=
  ∀ x, (f x → 2/3 ≤ c.mean (fun k => flag (v k x))) ∧
       (¬f x → c.mean (fun k => flag (v k x)) ≤ 1/3)

def Randomized (w : I → Bit X) (f : Bit X) (s t : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (v : K → Bit X),
    (∀ k, Circuit w (v k) s t) ∧ Good c v f

theorem Randomized.exact {w : I → Bit X} {f : Bit X} (h : Circuit w f s t) :
    Randomized w f s t := by
  let m : Coin Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  refine ⟨Unit,inferInstance,m,fun _ => f,fun _ => h,?_⟩
  intro x
  rw [Coin.const]
  constructor
  · intro hx; rw [flag_yes hx]; norm_num
  · intro hx; rw [flag_no hx]; norm_num

theorem Randomized.project {J : Type} {w : I → Bit X} {z : J → Bit Y} {f : Bit X}
    (h : Randomized w f s t) (p : Y → X) (hp : ∀ i, w i ∘ p ∈ source z) :
    Randomized z (f ∘ p) s t := by
  obtain ⟨K,i,c,v,b,g⟩ := h
  exact ⟨K,i,c,fun k => v k ∘ p,fun k => (b k).project p hp,fun x => g (p x)⟩

end

/-! ### Hypergraph -/

section
variable {V W : Type} {d k n s t : ℕ}

abbrev Edge (V : Type) (d : ℕ) := {T : Finset V // T.card = d}

abbrev Graph (V : Type) (d : ℕ) := Edge V d → Prop

def entry (T : Edge V d) (x : Graph V d) := x T

def completeOn (x : Graph V d) (S : Finset V) := ∀ T : Edge V d, T.val ⊆ S → x T

def Clique (V : Type) (d k : ℕ) : Bit (Graph V d) :=
  fun x => ∃ S, S.card = k ∧ completeOn x S

variable {S : Finset V} {x : Graph V d}

theorem completeOn.cut (h : completeOn x S) {T : Finset V} (e : T ⊆ S) : completeOn x T :=
  fun _ i => h _ (Subset.trans i e)

theorem completeOn.take (h : completeOn x S) (e : k ≤ S.card) : Clique V d k x := by
  obtain ⟨T,_,u,w⟩ := exists_subsuperset_card_eq (empty_subset S)
    (by simp) e
  exact ⟨_,w,h.cut u⟩

theorem completeOn.small (h : completeOn x S) (l : d ≤ S.card)
    {U : Finset V} (u : U ⊆ S) (v : U.card ≤ d) :
    ∃ T : Edge V d, x T ∧ U ⊆ T.val := by
  obtain ⟨T,z,y,w⟩ := exists_subsuperset_card_eq u v l
  exact ⟨⟨T,w⟩,h _ y,z⟩

theorem completeOn.pair (h : completeOn x S) (l : d ≤ S.card) (p : 2 ≤ d)
    {u v : V} (a : u ∈ S) (b : v ∈ S) :
    ∃ T : Edge V d, x T ∧ u ∈ T.val ∧ v ∈ T.val := by
  have e : ({u,v} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨T,y,z⟩ := h.small l (show ({u,v} : Finset V) ⊆ S from insert_subset a (singleton_subset_iff.mpr b)) (e.trans p)
  exact ⟨T,y,z (by simp),z (by simp)⟩

theorem completeOn.vertex (h : completeOn x S) (l : d ≤ S.card) (p : 0 < d)
    {u : V} (a : u ∈ S) : ∃ T : Edge V d, x T ∧ u ∈ T.val := by
  obtain ⟨T,y,z⟩ := h.small l (singleton_subset_iff.mpr a) (by rw [card_singleton]; exact p)
  exact ⟨T,y,z (by simp)⟩

def Edge.lift (e : V ↪ W) (T : Edge V d) : Edge W d :=
  ⟨T.val.map e,by rw [card_map,T.property]⟩

theorem Edge.inj (e : V ↪ W) : Function.Injective (Edge.lift (d:=d) e) :=
  fun _ _ h => Subtype.ext (map_injective e (congrArg Subtype.val h))

theorem literal {X J : Type} (w : J → Bit X) {p : Prop} (e : J → Prop)
    (hu : ∀ i j, e i → e j → i = j) :
    (fun x => p ∧ ∀ i, e i → w i x) ∈ source w := by
  by_cases hp : p
  · by_cases he : ∃ i, e i
    · obtain ⟨i,hi⟩ := he
      refine Or.inl ⟨i,funext fun x => propext ⟨fun a =>
        ⟨hp,fun j hj => hu i j hi hj ▸ a⟩,fun a => a.2 i hi⟩⟩
    push Not at he
    simpa [hp,he] using source.true_mem w
  simpa [hp] using source.false_mem w

end

/-! ### Pad -/

section
variable {V W : Type} [Fintype V] [Fintype W] {d k n s t : ℕ}
    {x : Graph V d} {e : V ↪ W} {P : Finset W}

def pad (e : V ↪ W) (P : Finset W) (x : Graph V d) : Graph W d :=
  fun T => T.val ⊆ univ.map e ∪ P ∧ ∀ U, Edge.lift e U = T → x U

omit [Fintype W] in
theorem pad_wire (e : V ↪ W) (P : Finset W) (T : Edge W d) :
    entry T ∘ pad e P ∈ source entry :=
  literal entry (p:=T.val ⊆ univ.map e ∪ P) (fun U => Edge.lift e U = T)
    fun _ _ i j => Edge.inj e (i.trans j.symm)

omit [Fintype W] in
theorem pad_up (f : Disjoint (univ.map e) P) (h : Clique V d k x) :
    Clique W d (k+P.card) (pad e P x) := by
  obtain ⟨S,u,w⟩ := h
  have a : S.map e ⊆ univ.map e := map_subset_map.mpr (subset_univ S)
  refine ⟨S.map e ∪ P,by rw [card_union_of_disjoint (Disjoint.mono_left a f),card_map,u],?_⟩
  intro T l
  refine ⟨Subset.trans l (union_subset_union a Subset.rfl),?_⟩
  rintro U rfl
  apply w U
  apply (map_subset_map (f:=e)).mp
  intro v hv
  rcases mem_union.mp (l hv) with k|k
  · exact k
  exact False.elim (disjoint_left.mp f (map_subset_map.mpr (subset_univ _) hv) k)

omit [Fintype W] in
theorem pad_down (l : d ≤ k) (dp : 0 < d)
    (h : Clique W d (k+P.card) (pad e P x)) : Clique V d k x := by
  obtain ⟨S,u,w⟩ := h
  let R := univ.filter (fun v => e v ∈ S)
  have a : S ⊆ R.map e ∪ P := by
    intro i hi
    obtain ⟨T,hT,m⟩ := w.vertex (by omega) dp hi
    rcases mem_union.mp (hT.1 m) with q|q
    · obtain ⟨v,_,rfl⟩ := mem_map.mp q
      exact mem_union_left _ (mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
    exact mem_union_right _ q
  have c : k ≤ R.card := by
    have b := (card_le_card a).trans (card_union_le _ _)
    rw [card_map] at b
    omega
  have cr : completeOn x R := by
    intro U hu
    apply (w (Edge.lift e U) _).2 U rfl
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp (hu hi)).2
  exact cr.take c

theorem Randomized.pad_down (h : Randomized entry (Clique W d n) s t)
    (l : d ≤ k) (dp : 0 < d) (kn : k ≤ n)
    (room : Fintype.card V + (n-k) ≤ Fintype.card W) :
    Randomized entry (Clique V d k) s t := by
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
  rw [← j]
  exact h.project _ (pad_wire _ _)

end

/-! ### Wide Model -/

section
def inputsReal {I X : Type} (v : I → Bit X) : Set (X → ℝ) :=
  {f | (∃ i, f = fun x => flag (v i x)) ∨ ∃ c, f = fun _ => c}

/-- Nondecreasing gates of fan-in at most t on arbitrary reals with unbounded precision.
Constants are free. -/
inductive WideRun {X : Type} (t : ℕ) (A : Set (X → ℝ)) : Set (X → ℝ) → ℕ → Prop where
  | start : WideRun t A A 0
  | combine {B s} {E : Type} [Fintype E] {g : E → X → ℝ} {h : (E → ℝ) → ℝ} :
      WideRun t A B s → Fintype.card E ≤ t → (∀ i, g i ∈ B) → Monotone h →
      WideRun t A (insert (fun x => h (fun i => g i x)) B) (s+1)

variable {V W X Y I J : Type} {s t k R : ℕ}
    {v : I → Bit X} {w : J → Bit Y} {A B : Set (X → ℝ)}
    {f g : X → ℝ} {u : Bit X}


def WideCircuit (v : I → Bit X) (u : Bit X) (s t : ℕ) :=
  ∃ A n, WideRun t (inputsReal v) A n ∧ n ≤ s ∧
    ∃ f ∈ A, ∃ t : ℝ, ∀ x, u x ↔ t ≤ f x

def WideCoins (v : I → Bit X) (u : Bit X) (s t : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (b : K → Bit X),
    (∀ k, WideCircuit v (b k) s t) ∧ Good c b u

theorem WideCoins.exact (h : WideCircuit v u s t) : WideCoins v u s t := by
  let m : Coin Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  refine ⟨Unit,inferInstance,m,fun _ => u,fun _ => h,?_⟩
  intro x
  rw [Coin.const]
  constructor
  · intro hx; rw [flag_yes hx]; norm_num
  · intro hx; rw [flag_no hx]; norm_num

theorem WideRun.pull {P : Set (Y → ℝ)} (h : WideRun t A B s) (φ : Y → X)
    (z : ∀ f ∈ A, f ∘ φ ∈ P) : ∃ C, WideRun t P C s ∧ ∀ f ∈ B, f ∘ φ ∈ C := by
  induction h with
  | start => exact ⟨_,.start,z⟩
  | combine _ i j mon ih =>
    obtain ⟨C,g,a⟩ := ih
    refine ⟨_,g.combine i (fun k => a _ (j k)) mon,?_⟩
    rintro f (rfl|l)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (a _ l)

theorem WideCircuit.project (h : WideCircuit v u s t) (φ : Y → X) (z : ∀ i, v i ∘ φ ∈ source w) :
    WideCircuit w (u ∘ φ) s t := by
  obtain ⟨A,n,r,b,f,c,t,e⟩ := h
  have d : ∀ g ∈ inputsReal v, g ∘ φ ∈ inputsReal w := by
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · rcases z i with ⟨j,q⟩|q
      · exact .inl ⟨j,by rw [q]; rfl⟩
      change (fun y => flag ((v i ∘ φ) y)) ∈ _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
      rcases q with l|l <;> rw [l] <;> exact .inr ⟨_,rfl⟩
    exact .inr ⟨a,rfl⟩
  obtain ⟨C,p,i⟩ := r.pull φ d
  exact ⟨_,_,p,b,_,i f c,t,fun y => e (φ y)⟩

theorem WideCoins.project (h : WideCoins v u s t) (φ : Y → X) (z : ∀ i, v i ∘ φ ∈ source w) :
    WideCoins w (u ∘ φ) s t := by
  obtain ⟨K,i,c,f,r,g⟩ := h
  exact ⟨K,i,c,fun k => f k ∘ φ,fun k => (r k).project φ z,fun y => g (φ y)⟩

end

end MonotoneClique

#print axioms MonotoneClique.Run.contains
#print axioms MonotoneClique.Run.extend
#print axioms MonotoneClique.Builds.free
#print axioms MonotoneClique.Builds.weaken
#print axioms MonotoneClique.Builds.use
#print axioms MonotoneClique.Builds.keep
#print axioms MonotoneClique.Builds.next
#print axioms MonotoneClique.Builds.assumeMore
#print axioms MonotoneClique.Builds.both
#print axioms MonotoneClique.Makes.free
#print axioms MonotoneClique.Builds.get
#print axioms MonotoneClique.Makes.weaken
#print axioms MonotoneClique.Makes.assumeMore
#print axioms MonotoneClique.Makes.after
#print axioms MonotoneClique.Makes.replace
#print axioms MonotoneClique.Makes.and
#print axioms MonotoneClique.Makes.or
#print axioms MonotoneClique.Makes.not
#print axioms MonotoneClique.Run.pull
#print axioms MonotoneClique.Makes.pull
#print axioms MonotoneClique.source.true_mem
#print axioms MonotoneClique.source.false_mem
#print axioms MonotoneClique.source.var_mem
#print axioms MonotoneClique.Circuit.project
#print axioms MonotoneClique.flag_yes
#print axioms MonotoneClique.flag_no
#print axioms MonotoneClique.flag_nn
#print axioms MonotoneClique.flag_le
#print axioms MonotoneClique.flag_mono
#print axioms MonotoneClique.flag_and
#print axioms MonotoneClique.flag_or
#print axioms MonotoneClique.flag_exists
#print axioms MonotoneClique.avg_mono
#print axioms MonotoneClique.avg_nn
#print axioms MonotoneClique.avg_add
#print axioms MonotoneClique.avg_sub
#print axioms MonotoneClique.avg_mul
#print axioms MonotoneClique.avg_sum
#print axioms MonotoneClique.avg_swap
#print axioms MonotoneClique.avg_iso
#print axioms MonotoneClique.avg_pair
#print axioms MonotoneClique.avg_union
#print axioms MonotoneClique.avg_const
#print axioms MonotoneClique.avg_upper
#print axioms MonotoneClique.avg_lower
#print axioms MonotoneClique.avg_reached
#print axioms MonotoneClique.Coin.le
#print axioms MonotoneClique.Coin.const
#print axioms MonotoneClique.Coin.avg
#print axioms MonotoneClique.Coin.add
#print axioms MonotoneClique.Coin.sub
#print axioms MonotoneClique.Randomized.exact
#print axioms MonotoneClique.Randomized.project
#print axioms MonotoneClique.completeOn.cut
#print axioms MonotoneClique.completeOn.take
#print axioms MonotoneClique.completeOn.small
#print axioms MonotoneClique.completeOn.pair
#print axioms MonotoneClique.completeOn.vertex
#print axioms MonotoneClique.Edge.inj
#print axioms MonotoneClique.literal
#print axioms MonotoneClique.pad_wire
#print axioms MonotoneClique.pad_up
#print axioms MonotoneClique.pad_down
#print axioms MonotoneClique.Randomized.pad_down
#print axioms MonotoneClique.WideCoins.exact
#print axioms MonotoneClique.WideRun.pull
#print axioms MonotoneClique.WideCircuit.project
#print axioms MonotoneClique.WideCoins.project
