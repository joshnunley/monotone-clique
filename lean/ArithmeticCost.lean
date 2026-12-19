import Labels
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Certificates

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Arithmetic -/

section
abbrev Wires (X F : Type) := Set (X → F)

/-- Arithmetic straight-line programs. Constants and copying are free.
Parallel composition has additive cost. Sequential composition shares all of
the first program's outputs. -/
inductive Steps {X F : Type} [Field F] : Wires X F → Wires X F → ℕ → Prop where
  | free {A B} : B ⊆ A → Steps A B 0
  | const (A) (c : F) : Steps A {fun _ => c} 0
  | add {A f g} : f ∈ A → g ∈ A → Steps A {f + g} 1
  | mul {A f g} : f ∈ A → g ∈ A → Steps A {f * g} 1
  | both {A B C s t} : Steps A B s → Steps A C t → Steps A (B ∪ C) (s+t)
  | next {A B C s t} : Steps A B s → Steps B C t → Steps A C (s+t)
  | weaken {A B s t} : Steps A B s → s ≤ t → Steps A B t

variable {F X I J : Type} [Field F] {A B C D : Wires X F} {f g h : X → F} {m n s t : ℕ}

abbrev Emit (A : Wires X F) (f : X → F) (s : ℕ) := Steps A {f} s

theorem Steps.use (g : Steps A B s) (e : C ⊆ B) : Steps A C s :=
  g.next (.free e)

theorem Steps.get (g : Steps A B s) (e : f ∈ B) : Emit A f s :=
  g.use (Set.singleton_subset_iff.mpr e)

theorem Steps.more (g : Steps A B s) (e : A ⊆ C) : Steps C B s := by
  simpa using (Steps.free e).next g

theorem Steps.keep (g : Steps A B s) : Steps A (A ∪ B) s := by
  simpa using (Steps.free Set.Subset.rfl).both g

theorem Steps.seq (a : Steps A B s) (b : Steps (A ∪ B) C t) : Steps A C (s+t) :=
  a.keep.next b

theorem emit_free (e : f ∈ A) : Emit A f 0 := .free (Set.singleton_subset_iff.mpr e)

theorem Steps.plus (a : Emit A f s) (b : Emit A g t) : Emit A (f+g) (s+t+1) :=
  (a.both b).next (.add (by simp) (by simp))

theorem Steps.times (a : Emit A f s) (b : Emit A g t) : Emit A (f*g) (s+t+1) :=
  (a.both b).next (.mul (by simp) (by simp))

theorem Steps.smul (a : Emit A f s) (c : F) :
    Emit A (fun x => c * f x) (s+1) := by
  have k := (Steps.const A c).times a
  rw [zero_add] at k
  exact k

theorem Steps.minus (a : Emit A f s) : Emit A (-f) (s+1) := by
  have k := a.smul (-1)
  simp only [neg_one_mul] at k
  exact k

theorem Steps.diff (a : Emit A f s) (b : Emit A g t) : Emit A (f-g) (s+t+2) := by
  simpa only [sub_eq_add_neg,Nat.add_assoc] using a.plus b.minus

theorem Steps.congr (a : Emit A f s) (e : ∀ x, f x = g x) : Emit A g s :=
  (funext e) ▸ a

end

/-! ### Batch -/

section
variable {F X I J : Type} [Field F] {A B C D : Wires X F} {f g h : X → F} {m n s t : ℕ}

theorem parallel (T : Finset I) {w : I → Wires X F} (p : ∀ i ∈ T, Steps A (w i) s) :
    Steps A {f | ∃ i ∈ T, f ∈ w i} (T.card*s) := by
  induction T using Finset.induction_on with
  | empty => rw [card_empty,zero_mul]; exact .free (by simp)
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    refine ((p i (mem_insert_self _ _)).both (ih fun j hj => p j (mem_insert_of_mem hj))).use ?_
    rintro f ⟨j,hj,u⟩
    rcases mem_insert.mp hj with rfl|h
    · exact .inl u
    exact .inr ⟨j,h,u⟩

theorem batch [Fintype I] {w : I → Wires X F} (p : ∀ i, Steps A (w i) s) :
    Steps A (⋃ i, w i) (Fintype.card I*s) := by
  rw [← card_univ]
  refine (parallel univ (w:=w) fun i _ => p i).use ?_
  intro f h
  obtain ⟨i,u⟩ := Set.mem_iUnion.mp h
  exact ⟨i,mem_univ i,u⟩

theorem emit_all [Fintype I] {w : I → X → F} (p : ∀ i, Emit A (w i) s) :
    Steps A (Set.range w) (Fintype.card I*s) := by
  refine (batch (w:=fun i => {w i}) p).use ?_
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,rfl⟩

theorem emit_sum (T : Finset I) {w : I → X → F} (p : ∀ i ∈ T, Emit A (w i) s) :
    Emit A (fun x => ∑ i ∈ T, w i x) (T.card*(s+1)) := by
  induction T using Finset.induction_on with
  | empty => simpa using Steps.const A 0
  | @insert i T hi ih =>
    have e := (p i (mem_insert_self _ _)).plus (ih fun j hj => p j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi,add_mul,one_mul,show T.card*(s+1)+(s+1) =
      s+T.card*(s+1)+1 by omega]
    exact e.congr fun x => by rw [sum_insert hi]; rfl

theorem emit_univ [Fintype I] {w : I → X → F} (p : ∀ i, Emit A (w i) s) :
    Emit A (fun x => ∑ i, w i x) (Fintype.card I*(s+1)) := by
  simpa only [card_univ] using emit_sum univ (w:=w) (fun i _ => p i)

theorem emit_linear [Fintype I] {w : I → X → F} (p : ∀ i, Emit A (w i) s) (c : I → F) :
    Emit A (fun x => ∑ i, c i * w i x) (Fintype.card I*(s+2)) :=
  emit_univ (w:=fun i x => c i * w i x) (fun i => (p i).smul (c i))

end

/-! ### Logic -/

section
variable {X I : Type} {A B : Pool X} {f g : Bit X} {s t : ℕ}

def Fixed (A : Pool X) := ∀ p, (fun _ => p) ∈ A

theorem Panel.fixed {S V : Type} [Nonempty S] (p : Panel X S V) : Fixed p.shows :=
  fun _ => p.const _

theorem Fixed.more (h : Fixed A) (u : A ⊆ B) : Fixed B := fun p => u (h p)

theorem Fixed.make (h : Fixed A) (p : Prop) : Makes A (fun _ => p) 0 0 := .free (h p)

theorem build_family (T : Finset I) {w : I → Pool X}
    (p : ∀ i ∈ T, Builds A (w i) s s) :
    Builds A {f | ∃ i ∈ T, f ∈ w i} (T.card*s) (T.card*s) := by
  induction T using Finset.induction_on with
  | empty => rw [card_empty,zero_mul]; exact .free (by simp)
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    refine ((p i (mem_insert_self _ _)).both (ih fun j hj => p j (mem_insert_of_mem hj))).use ?_
    rintro f ⟨j,hj,u⟩
    rcases mem_insert.mp hj with rfl|h
    · exact .inl u
    exact .inr ⟨j,h,u⟩

theorem build_bits [Fintype I] {g : I → Bit X} (h : ∀ i, Makes A (g i) s s) :
    Builds A (Set.range g) (Fintype.card I*s) (Fintype.card I*s) := by
  rw [← card_univ]
  refine (build_family univ (w:=fun i => {g i}) (fun i _ => h i)).use ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨i,mem_univ _,rfl⟩

theorem makes_forall (T : Finset I) (a : Fixed A) {g : I → Bit X}
    (h : ∀ i, Makes A (g i) s s) :
    Makes A (fun x => ∀ i ∈ T, g i x) (T.card*(s+1)) (T.card*(s+1)) := by
  induction T using Finset.induction_on with
  | empty => simpa using a.make True
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    exact (((h i).and ih).weaken (by omega) (by omega)).replace fun x => by simp

theorem makes_all [Fintype I] (a : Fixed A) {g : I → Bit X} (h : ∀ i, Makes A (g i) s s) :
    Makes A (fun x => ∀ i, g i x) (Fintype.card I*(s+1)) (Fintype.card I*(s+1)) := by
  simpa using makes_forall univ a h

theorem xor_gate (u : f ∈ A) (v : g ∈ A) :
    Makes A (fun x => (f x ∨ g x) ∧ ¬(f x ∧ g x)) 4 4 := by
  have a := Makes.free u
  have b := Makes.free v
  exact ((a.or b).and (a.and b).not).weaken (by decide) (by decide)

def high (u : X → F₂) : Bit X := fun x => u x = 1

theorem one_bit (c : F₂) : c = 0 ∨ c = 1 := (by decide : ∀ a : F₂, a = 0 ∨ a = 1) c

theorem Makes.xor {u v : X → F₂} (a : Makes A (high u) s s) (b : Makes A (high v) t t) :
    Makes A (high (u+v)) (s+t+4) (s+t+4) := by
  have d := Builds.both a b
  have r := xor_gate (f:=high u) (g:=high v) (A:={high u} ∪ {high v}) (by simp) (by simp)
  refine (r.after d).replace ?_
  intro x
  simp only [high,Pi.add_apply]
  rcases one_bit (u x) with e|e <;> rcases one_bit (v x) with h|h <;>
    simp [e,h,show (1:F₂)+1 = 0 by decide]

end

/-! ### Bit Cost -/

section
variable {X I : Type} {A B : Pool X} {f g : Bit X} {s t : ℕ}

theorem parity_cost (T : Finset I) (a : Fixed A) {g : I → X → F₂}
    (p : ∀ i, Makes A (high (g i)) s s) :
    Makes A (high (fun x => ∑ i ∈ T, g i x)) (T.card*(s+4)) (T.card*(s+4)) := by
  induction T using Finset.induction_on with
  | empty => simp only [card_empty,zero_mul,sum_empty]; exact a.make _
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,show T.card*(s+4)+(s+4) =
      s+T.card*(s+4)+4 by omega]
    exact ((p i).xor ih).replace fun x => by rw [high,high,Pi.add_apply,sum_insert hi]

theorem dot_gate {u v : X → F₂} (a : Fixed A) (p : high u ∈ A) (q : high v ∈ A)
    (c : F₂) : Makes A (high (fun x => (u x*v x)*c)) 1 1 := by
  rcases one_bit c with rfl|rfl
  · simp only [mul_zero]; exact (a.make _).weaken (by decide) (by decide)
  refine (((Makes.free p).and (.free q)).weaken (by decide) (by decide)).replace ?_
  intro x
  simp only [high,mul_one]
  rcases one_bit (u x) with e|e <;> rcases one_bit (v x) with h|h <;> simp [e,h]

theorem sum_gate [Fintype I] {u v : I → X → F₂} (a : Fixed A)
    (p : ∀ i, high (u i) ∈ A) (q : ∀ i, high (v i) ∈ A) (c : I → F₂) :
    Makes A (high (fun x => ∑ i, (u i x*v i x)*c i)) (Fintype.card I*5) (Fintype.card I*5) := by
  simpa only [card_univ] using parity_cost univ a (g:=fun i x => (u i x*v i x)*c i)
    (fun i => dot_gate a (p i) (q i) (c i))

theorem agree_gate {u v : X → F₂} (p : high u ∈ A) (q : high v ∈ A) :
    Makes A (fun x => u x = v x) 5 5 := by
  refine ((xor_gate p q).not).replace ?_
  intro x
  simp only [high]
  rcases one_bit (u x) with e|e <;> rcases one_bit (v x) with h|h <;> simp [e,h]

end

/-! ### Digits -/

section
variable {F X I J : Type} [Field F] {A B C D : Wires X F} {f g h : X → F} {m n s t : ℕ}
variable [Algebra F₂ F] [Fintype I] (e : Module.Basis I F₂ F) {P Q : Pool X}

def digit (f : X → F) (i : I) (x : X) := e.equivFun (f x) i

def lights (f : X → F) (i : I) := high (digit e f i)

def bits (A : Wires X F) : Pool X := {p | ∃ f ∈ A, ∃ i, lights e f i = p}

theorem bits_le : bits e A ⊆ P ↔ ∀ f ∈ A, ∀ i, lights e f i ∈ P := by
  constructor
  · exact fun h f u i => h ⟨f,u,i,rfl⟩
  rintro h _ ⟨f,u,i,rfl⟩
  exact h f u i

theorem bits_mono (h : A ⊆ B) : bits e A ⊆ bits e B :=
  (bits_le e).mpr fun f u i => ⟨f,h u,i,rfl⟩

theorem bits_single (f : X → F) : bits e {f} = Set.range (lights e f) := by
  ext p
  simp [bits,Set.mem_range]

theorem bits_both (A B : Wires X F) : bits e (A ∪ B) = bits e A ∪ bits e B := by
  ext p
  simp only [bits,Set.mem_ofPred_eq,Set.mem_union]
  constructor
  · rintro ⟨f,u|u,i,h⟩
    · exact .inl ⟨f,u,i,h⟩
    exact .inr ⟨f,u,i,h⟩
  rintro (⟨f,u,i,h⟩|⟨f,u,i,h⟩)
  · exact ⟨f,.inl u,i,h⟩
  exact ⟨f,.inr u,i,h⟩

theorem coords_mul (u v : F) (k : I) :
    e.equivFun (u*v) k = ∑ i : I × I, (e.equivFun u i.1 * e.equivFun v i.2) *
      e.equivFun (e i.1 * e i.2) k := by
  have w (u : F) : ∑ i, e.equivFun u i • e i = u := by
    rw [e.equivFun_apply,e.sum_repr]
  have t : u*v = (∑ i, e.equivFun u i • e i) * (∑ j, e.equivFun v j • e j) := by
    rw [w,w]
  rw [t]
  simp only [Fintype.sum_prod_type,sum_mul,mul_sum,map_sum,Finset.sum_apply,
    smul_mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]

theorem digit_gate (a : Fixed P) (u : ∀ i, lights e f i ∈ P) (v : ∀ i, lights e g i ∈ P)
    (k : I) :
    Makes P (lights e (f*g) k) (Fintype.card I^2*5) (Fintype.card I^2*5) := by
  rw [sq,← Fintype.card_prod]
  refine (sum_gate (I:=I × I) (u:=fun i => digit e f i.1) (v:=fun i => digit e g i.2)
    a (fun i => u i.1) (fun i => v i.2) (fun i => e.equivFun (e i.1 * e i.2) k)).replace ?_
  intro x
  simp only [lights,high,digit,Pi.mul_apply,coords_mul e (f x) (g x)]

end

/-! ### Compile -/

section
variable {F X I J : Type} [Field F] {A B C D : Wires X F} {f g h : X → F} {m n s t : ℕ}
variable [Algebra F₂ F] [Fintype I] (e : Module.Basis I F₂ F) {P Q : Pool X}

def gateCost (w : ℕ) := w*(4+w^2*5)

theorem digit_plus (u : ∀ i, lights e f i ∈ P) (v : ∀ i, lights e g i ∈ P)
    (k : I) : Makes P (lights e (f+g) k) 4 4 := by
  have a : Makes P (high (digit e f k)) 0 0 := .free (u k)
  have b : Makes P (high (digit e g k)) 0 0 := .free (v k)
  refine (a.xor b).replace ?_
  intro x
  simp only [lights,high,digit,Pi.add_apply,map_add]

theorem Steps.compile (z : Steps A B s) (a : Fixed P) (p : bits e A ⊆ P) :
    Builds P (bits e B) (s*gateCost (Fintype.card I)) (s*gateCost (Fintype.card I)) := by
  induction z generalizing P with
  | free h =>
    rw [zero_mul]
    exact .free ((bits_mono e h).trans p)
  | const A c =>
    rw [zero_mul,bits_single]
    apply Builds.free
    rintro _ ⟨i,rfl⟩
    exact a (e.equivFun c i = 1)
  | add h k =>
    have d := build_bits (digit_plus e ((bits_le e).mp p _ h) ((bits_le e).mp p _ k))
    rw [bits_single,one_mul,gateCost]
    exact d.weaken (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  | mul h k =>
    have d := build_bits (digit_gate e a ((bits_le e).mp p _ h) ((bits_le e).mp p _ k))
    rw [bits_single,one_mul,gateCost]
    exact d.weaken (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  | both _ _ ih jh =>
    rw [bits_both,add_mul]
    exact (ih a p).both (jh a p)
  | next _ _ ih jh =>
    rw [add_mul]
    exact (ih a p).keep.next (jh (a.more Set.subset_union_left) Set.subset_union_right)
  | weaken _ h ih =>
    exact (ih a p).weaken (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h)

theorem check_word (a : Fixed P) (u : ∀ i, lights e f i ∈ P) (v : ∀ i, lights e g i ∈ P) :
    Makes P (fun x => f x = g x) (Fintype.card I*6) (Fintype.card I*6) := by
  have q (i : I) := agree_gate (u:=digit e f i) (v:=digit e g i) (u i) (v i)
  refine (makes_all a q).replace ?_
  intro x
  exact ⟨fun t => e.equivFun.injective (funext t),
    fun t i => by simp only [digit,t]⟩

end

/-! ### Equality -/

section
variable {F X I J : Type} [Field F] {A B C D : Wires X F} {f g h : X → F} {m n s t : ℕ}
variable [Algebra F₂ F] [Fintype I] (e : Module.Basis I F₂ F) {P Q : Pool X}

def Matches (u v : J → X → F) (x : X) := ∀ j, u j x = v j x

theorem check_equal [Fintype J] (a : Fixed P) {u v : J → X → F}
    (g : bits e B ⊆ P) (h : ∀ j, u j ∈ B)
    (t : ∀ j, v j ∈ B ∨ ∃ c, v j = fun _ => c) :
    let tests := Fintype.card J * (Fintype.card I * 6 + 1)
    Makes P (Matches u v) tests tests := by
  have w (j : J) (i : I) : lights e (v j) i ∈ P := by
    rcases t j with k | ⟨c,l⟩
    · exact (bits_le e).mp g _ k i
    rw [l]
    exact a (e.equivFun c i = 1)
  exact makes_all a fun j => check_word e a ((bits_le e).mp g _ (h j)) (w j)

theorem Steps.check [Fintype J] {L : Type} [Fintype L]
    (z : Steps A B s) (a : Fixed P) (p : bits e A ⊆ P)
    {u v : J → X → F} {w : L → X → F} (b : L → F)
    (h : ∀ j, u j ∈ B) (t : ∀ j, v j ∈ B) (c : ∀ j, w j ∈ B) :
    let cost := s*gateCost (Fintype.card I) +
      ((Fintype.card J+Fintype.card L)*(Fintype.card I*6+1)+1)
    Makes P (fun x => Matches u v x ∧ ∀ j, w j x = b j) cost cost := by
  intro cost
  have q := z.compile e a p
  have d := a.more (Set.subset_union_left (t:=bits e B))
  have l := check_equal e d Set.subset_union_right h (v:=v) (fun j => Or.inl (t j))
  have r := check_equal e d Set.subset_union_right c (v:=fun j _ => b j)
    (fun j => Or.inr ⟨_,rfl⟩)
  unfold cost
  rw [add_mul]
  exact ((l.and r).weaken le_rfl (Nat.le_succ _)).after q.keep

end

end MonotoneClique

#print axioms MonotoneClique.Steps.use
#print axioms MonotoneClique.Steps.get
#print axioms MonotoneClique.Steps.more
#print axioms MonotoneClique.Steps.keep
#print axioms MonotoneClique.Steps.seq
#print axioms MonotoneClique.emit_free
#print axioms MonotoneClique.Steps.plus
#print axioms MonotoneClique.Steps.times
#print axioms MonotoneClique.Steps.smul
#print axioms MonotoneClique.Steps.minus
#print axioms MonotoneClique.Steps.diff
#print axioms MonotoneClique.Steps.congr
#print axioms MonotoneClique.parallel
#print axioms MonotoneClique.batch
#print axioms MonotoneClique.emit_all
#print axioms MonotoneClique.emit_sum
#print axioms MonotoneClique.emit_univ
#print axioms MonotoneClique.emit_linear
#print axioms MonotoneClique.Panel.fixed
#print axioms MonotoneClique.Fixed.more
#print axioms MonotoneClique.Fixed.make
#print axioms MonotoneClique.build_family
#print axioms MonotoneClique.build_bits
#print axioms MonotoneClique.makes_forall
#print axioms MonotoneClique.makes_all
#print axioms MonotoneClique.xor_gate
#print axioms MonotoneClique.one_bit
#print axioms MonotoneClique.Makes.xor
#print axioms MonotoneClique.parity_cost
#print axioms MonotoneClique.dot_gate
#print axioms MonotoneClique.sum_gate
#print axioms MonotoneClique.agree_gate
#print axioms MonotoneClique.bits_le
#print axioms MonotoneClique.bits_mono
#print axioms MonotoneClique.bits_single
#print axioms MonotoneClique.bits_both
#print axioms MonotoneClique.coords_mul
#print axioms MonotoneClique.digit_gate
#print axioms MonotoneClique.digit_plus
#print axioms MonotoneClique.Steps.compile
#print axioms MonotoneClique.check_word
#print axioms MonotoneClique.check_equal
#print axioms MonotoneClique.Steps.check
