import Compression
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Block Cost -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
theorem Frame.both_bounds (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L) (lw : ∀ w, (W w).card ≤ L)
    {a : Finset V → ℝ} {A B H : ℝ} (na : 0 ≤ A) (nb : 0 ≤ B) (nh : 0 ≤ H)
    (ha : ∀ S, |a S| ≤ A) {b c : Factor V} (hb : Factors b) (hc : Factors c)
    (hp : prob P ≤ B^2) (hh : avg (fun w => flag (Q w)) ≤ H^2) :
    avg (MonotoneClique.weighted x y C W P Q L a b c) ≤ (2:ℝ)^(276*L) * A * B * H := by
  have l (v : X) : (C v).card ≤ 64*L := (lc v).trans (by omega)
  have r (w : Y) : (W w).card ≤ 64*L := (lw w).trans (by omega)
  have e (S : Finset V) (s : S ∈ band V (64*L)) := mem_band.mp s
  have f : avg (fun v => flag (P v)^2) ≤ B^2 := by simpa only [flag_sq,prob] using hp
  have g : avg (fun w => flag (Q w)^2) ≤ H^2 := by simpa only [flag_sq]
  have h (S T : Finset V) : |boost L S T * b S T| ≤ 2^(20*L) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb S T)).trans (boost_bound L S T)
  refine (bound_kernel na (by positivity) (by positivity) (fun S _ => ha S)
    (o.left.adaptive e l (b:=fun S T => boost L S T * b S T) (fun S _ => h S) f)
    (o.right.adaptive e r (b:=c) (fun S _ => hc S) g)).trans_eq ?_
  rw [show 276*L = (64*L*2+20*L)+64*L*2 by omega,pow_add,pow_add (2:ℝ) (64*L*2),
    pow_mul (2:ℝ) (64*L)]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem Frame.block (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L) (lw : ∀ w, (W w).card ≤ L)
    {b c : Factor V} (hb : Factors b) (hc : Factors c) :
    avg (MonotoneClique.weighted x y C W P Q L (highScale (63*L)) b c) ≤
      rho (291*L)*(prob P + prob Q) := by
  have p : 0 ≤ prob P := avg_nn fun _ => flag_nn _
  have q : 0 ≤ prob Q := avg_nn fun _ => flag_nn _
  have h := o.both_bounds (P:=P) (Q:=Q) lc lw (rho_pos _).le
    (Real.sqrt_nonneg (prob P)) (Real.sqrt_nonneg (prob Q)) (high_bound L) hb hc
    (Real.sq_sqrt p).symm.le (Real.sq_sqrt q).symm.le
  rw [show 567*L = 276*L+291*L by omega,rho_add,← mul_assoc,rho_cancel,one_mul,mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (rho_pos _).le)
  nlinarith [sq_nonneg (Real.sqrt (prob P)-Real.sqrt (prob Q)),Real.sq_sqrt p,Real.sq_sqrt q]

end

/-! ### Blocks Cost -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
theorem Frame.blockLeft (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (hit : ∀ v, P v → holds (x v) (C v))
    (miss : ∀ v w, P v → Q w → ¬holds (y w) (C v)) :
    avg (mass x y C P Q L) ≤ rho (291*L)*(prob P + prob Q) := by
  have u := cutResidual (x:=x) (y:=y) (C:=C) (W:=fun _ => ∅) (P:=P) (Q:=Q)
    (fun p => C p.1) (fun p => lc p.1) (b:=tailCut (63*L)) (c:=unitFactor)
  refine Eq.trans_le (congrArg avg (u ?_ (by simp [unitFactor])))
    (o.block lc (by simp) (cut_cap _) unit_cap)
  intro v w a b
  have h := miss v w a b
  unfold holds at h
  push Not at h
  obtain ⟨i,hi,q⟩ := h
  exact ⟨i,hi,fun _ r => pair_left (lc v) hi (hit v a i hi) q r⟩

omit [Nonempty X] [Nonempty Y] in
theorem Frame.blockRight (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (lw : ∀ w, (W w).card ≤ L) (hit : ∀ v, P v → holds (x v) (C v))
    (found : ∀ w, Q w → holds (y w) (W w))
    (miss : ∀ v w, P v → Q w → ¬holds (x v) (W w)) :
    avg (mass x y C P Q L) ≤ rho (291*L)*(prob P + prob Q) := by
  have u := cutResidual (x:=x) (y:=y) (C:=C) (W:=W) (P:=P) (Q:=Q)
    (fun p => W p.2) (fun p => lw p.2) (b:=unitFactor) (c:=tailCut (63*L))
  refine Eq.trans_le (congrArg avg (u ?_ (by simp [unitFactor])))
    (o.block lc lw unit_cap (cut_cap _))
  intro v w a b
  have h := miss v w a b
  unfold holds at h
  push Not at h
  obtain ⟨i,hi,q⟩ := h
  exact ⟨i,hi,fun _ r => pair_right (fun t => q (hit v a i t)) q (found w b i hi) r⟩


def lo (P : X → Prop) (a : X → ℕ) (t : ℕ) (i : X) := P i ∧ a i < t
def hi (P : X → Prop) (a : X → ℕ) (t : ℕ) (i : X) := P i ∧ t ≤ a i

omit [Nonempty X] in
theorem prob_halves (P : X → Prop) (a : X → ℕ) (t : ℕ) :
    prob (lo P a t) + prob (hi P a t) = prob P := by
  rw [prob,prob,prob,← avg_add]
  congr 1
  funext i
  by_cases h : a i < t
  · simp [lo,hi,h,not_le.mpr h]
  simp [lo,hi,h,le_of_not_gt h]

omit [Nonempty X] [Nonempty Y] in
theorem mass_four (P : X → Prop) (Q : Y → Prop) (a : X → ℕ) (b : Y → ℕ) (t : ℕ) :
    avg (mass x y C P Q L) =
    avg (mass x y C (lo P a t) (lo Q b t) L) +
    avg (mass x y C (hi P a t) (hi Q b t) L) +
    avg (mass x y C (lo P a t) (hi Q b t) L) +
    avg (mass x y C (hi P a t) (lo Q b t) L) := by
  rw [← avg_add,← avg_add,← avg_add]
  congr 1
  funext p
  rcases lt_or_ge (a p.1) t with u|u <;> rcases lt_or_ge (b p.2) t with v|v <;>
    simp [mass,summand,lo,hi,u,v,not_le,not_lt,masked]

end

/-! ### Triangles -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}



/-- A triangular split for the comparison kernel. The cost is linear in the
number of binary digits of the score ranks, independent of the number of cuts. -/
theorem Frame.triangle (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (lw : ∀ w, (W w).card ≤ L) (a : X → ℕ) (b : Y → ℕ) (m t : ℕ)
    (hit : ∀ v, P v → holds (x v) (C v)) (found : ∀ w, Q w → holds (y w) (W w))
    (px : ∀ i, P i → t ≤ a i ∧ a i < t + 2^m)
    (py : ∀ i, Q i → t ≤ b i ∧ b i < t + 2^m)
    (left : ∀ i j, P i → Q j → b j < a i → ¬holds (y j) (C i))
    (right : ∀ i j, P i → Q j → a i ≤ b j → ¬holds (x i) (W j)) :
    avg (mass x y C P Q L) ≤ (m+1:ℝ)*rho (291*L)*(prob P + prob Q) := by
  induction m generalizing t P Q with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    refine o.blockRight lc lw hit found (fun i j v w => right i j v w ?_)
    have := px i v
    have := py j w
    omega
  | succ m ih =>
    let u := t+2^m
    have e : t + 2^(m+1) = u+2^m := by unfold u; rw [pow_succ]; omega
    have low := ih (P:=lo P a u) (Q:=lo Q b u) t
      (fun _ i => hit _ i.1) (fun _ j => found _ j.1)
      (fun _ i => ⟨(px _ i.1).1,i.2⟩) (fun _ j => ⟨(py _ j.1).1,j.2⟩)
      (fun _ _ i j => left _ _ i.1 j.1) (fun _ _ i j => right _ _ i.1 j.1)
    have high := ih (P:=hi P a u) (Q:=hi Q b u) u
      (fun _ i => hit _ i.1) (fun _ j => found _ j.1)
      (fun _ i => ⟨i.2,by rw [← e]; exact (px _ i.1).2⟩)
      (fun _ j => ⟨j.2,by rw [← e]; exact (py _ j.1).2⟩)
      (fun _ _ i j => left _ _ i.1 j.1) (fun _ _ i j => right _ _ i.1 j.1)
    have lt := o.blockLeft (P:=hi P a u) (Q:=lo Q b u) lc
      (fun _ i => hit _ i.1) (fun _ _ i j => left _ _ i.1 j.1 (j.2.trans_le i.2))
    have gt := o.blockRight (P:=lo P a u) (Q:=hi Q b u) lc lw
      (fun _ i => hit _ i.1) (fun _ j => found _ j.1)
      (fun _ _ i j => right _ _ i.1 j.1 (i.2.le.trans j.2))
    rw [mass_four P Q a b u,Nat.cast_succ]
    refine (add_le_add (add_le_add (add_le_add low high) gt) lt).trans_eq ?_
    conv => rhs; rw [← prob_halves P a u,← prob_halves Q b u]
    ring

end

/-! ### Ordered Frame -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

variable [Nonempty X] [Nonempty Y]

theorem triangle_price (b : m+1 ≤ 2^(100*L)) (h : 0 < L) {r s : ℝ}
    (p : r ≤ 1) (q : s ≤ 1) :
    rho (24*L) + (m+1:ℝ)*rho (291*L)*(r+s) ≤ rho (20*L) := by
  have i : (m+1:ℝ) ≤ 2^(100*L) := by exact_mod_cast b
  have e := mul_le_mul_of_nonneg_right i (rho_pos (291*L)).le
  conv at e => rhs; rw [show 291*L = 100*L+191*L by omega,rho_add,← mul_assoc,rho_cancel,one_mul]
  have f : (m+1:ℝ)*rho (291*L)*(r+s) ≤ (m+1:ℝ)*rho (291*L)*2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (rho_pos _).le)
  have d := rho_antitone (show 20*L+2 ≤ 191*L by omega)
  have c := rho_antitone (show 20*L+2 ≤ 24*L by omega)
  rw [rho_add] at d c
  have j : rho 2 = 1/4 := by norm_num [rho]
  rw [j] at d c
  linarith [rho_pos (20*L)]

theorem Frame.ordered (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (lw : ∀ w, (W w).card ≤ L) (a : X → ℕ) (b : Y → ℕ)
    (hit : ∀ v, P v → holds (x v) (C v)) (found : ∀ w, holds (y w) (W w))
    (px : ∀ i, a i < 2^m) (py : ∀ j, b j < 2^m)
    (left : ∀ i j, P i → ¬Q j → b j < a i → ¬holds (y j) (C i))
    (right : ∀ i j, P i → ¬Q j → a i ≤ b j → ¬holds (x i) (W j))
    (budget : m+1 ≤ 2^(100*L)) (p : 0 < L) (q : prob Q ≤ rho (600*L)) :
    prob P ≤ rho (20*L) := by
  have e := mass_split x y C P (fun _ => True) (fun j => ¬Q j) L
  have z : mass x y C P (fun _ => False) L = fun _ => 0 := by
    ext
    simp [mass,summand]
  simp only [true_and,not_true,not_not,z,avg_const,add_zero,o.integral] at e
  have t := o.triangle (P:=P) (Q:=fun j => ¬Q j) lc lw a b m 0 hit (fun j _ => found j)
    (fun i _ => ⟨Nat.zero_le _,by simpa using px i⟩)
    (fun j _ => ⟨Nat.zero_le _,by simpa using py j⟩) left right
  exact e.trans_le ((add_le_add (o.main lc q) t).trans
    (triangle_price budget p (avg_upper fun _ => flag_le _) (avg_upper fun _ => flag_le _)))

end

/-! ### Profiles -/

section
variable {V X Y I : Type} {S T : Finset V} {F G : Family V} {L R k : ℕ}
    {f g : Bit V → ℝ} {z u : Bit V} {a : Finset V → ℝ}
    {A : Finset (Finset V × I)}

def mark (S : Finset V) : Bit V := fun i => i ∈ S

theorem mark_le : mark S ≤ z ↔ holds z S := Iff.rfl

def LocalValue (L : ℕ) (f : Bit V → ℝ) :=
  Monotone f ∧ ∀ z, ∃ S : Finset V, S.card ≤ L ∧ holds z S ∧ f (mark S) = f z

theorem LocalValue.combine (l : LocalValue k f) (r : LocalValue k g)
    {h : ℝ → ℝ → ℝ} (m : ∀ {a b c d}, a ≤ c → b ≤ d → h a b ≤ h c d) :
    LocalValue (2*k) (fun z => h (f z) (g z)) := by
  refine ⟨fun _ _ e => m (l.1 e) (r.1 e),fun z => ?_⟩
  obtain ⟨S,s,b,u⟩ := l.2 z
  obtain ⟨T,t,c,v⟩ := r.2 z
  have e : mark (S ∪ T) ≤ z := fun i w => (mem_union.mp w).elim (b i) (c i)
  refine ⟨_,(card_union_le S T).trans (by omega),e,le_antisymm (m (l.1 e) (r.1 e)) ?_⟩
  exact m (u.symm.trans_le (l.1 (show mark S ≤ mark (S ∪ T) from
    fun _ w => mem_union_left _ w))) (v.symm.trans_le (r.1
      (show mark T ≤ mark (S ∪ T) from fun _ w => mem_union_right _ w)))

def supportSet (F : Family V) (z : Bit V) := F.filter fun S => holds z S

def peak (F : Family V) (a : Finset V → ℝ) (z : Bit V) :=
  if h : (supportSet F z).Nonempty then (supportSet F z).sup' h a else 0

theorem has_support (p : ∅ ∈ F) (z : Bit V) : (supportSet F z).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨p,by simp [holds]⟩⟩

theorem attain (p : ∅ ∈ F) (a : Finset V → ℝ) (z : Bit V) :
    ∃ S ∈ F, holds z S ∧ a S = peak F a z := by
  rw [peak,dif_pos (has_support p z)]
  obtain ⟨S,s,t⟩ := exists_mem_eq_sup' (has_support p z) a
  exact ⟨_,(mem_filter.mp s).1,(mem_filter.mp s).2,t.symm⟩

theorem peak_le (p : ∅ ∈ F) (a : Finset V → ℝ) (s : S ∈ F) (h : holds z S) :
    a S ≤ peak F a z := by
  rw [peak,dif_pos (has_support p z)]
  exact le_sup' a (mem_filter.mpr ⟨s,h⟩)

theorem peak_mono (p : ∅ ∈ F) (a : Finset V → ℝ) : Monotone (peak F a) := by
  intro x y g
  obtain ⟨S,s,b,t⟩ := attain p a x
  exact t.symm.trans_le (peak_le p _ s (b.increase g))

theorem peak_local (p : ∅ ∈ F) (a : Finset V → ℝ) (l : Short L F) :
    LocalValue L (peak F a) := by
  refine ⟨peak_mono p _,fun z => ?_⟩
  obtain ⟨S,s,b,t⟩ := attain p a z
  exact ⟨_,l _ s,b,le_antisymm (peak_mono p a b) (t.symm.trans_le (peak_le p _ s (fun _ i => i)))⟩

end

end MonotoneClique

#print axioms MonotoneClique.Frame.both_bounds
#print axioms MonotoneClique.Frame.block
#print axioms MonotoneClique.Frame.blockLeft
#print axioms MonotoneClique.Frame.blockRight
#print axioms MonotoneClique.prob_halves
#print axioms MonotoneClique.mass_four
#print axioms MonotoneClique.Frame.triangle
#print axioms MonotoneClique.triangle_price
#print axioms MonotoneClique.Frame.ordered
#print axioms MonotoneClique.mark_le
#print axioms MonotoneClique.LocalValue.combine
#print axioms MonotoneClique.has_support
#print axioms MonotoneClique.attain
#print axioms MonotoneClique.peak_le
#print axioms MonotoneClique.peak_mono
#print axioms MonotoneClique.peak_local
