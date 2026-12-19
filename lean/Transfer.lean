import Correlation
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Weight -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

abbrev Factor (V : Type) := Finset V → Finset V → ℝ

def weighted (x : X → Bit V) (y : Y → Bit V) (C : X → Finset V)
    (W : Y → Finset V) (P : X → Prop) (Q : Y → Prop)
    (L : ℕ) (a : Finset V → ℝ) (b c : Factor V) :=
  kernel (band V (64*L)) a
    (masked (signs x) (fun z => flag (P z)) C (fun S T => boost L S T * b S T))
    (masked (rare y) (fun z => flag (Q z)) W c)

def mass (x : X → Bit V) (y : Y → Bit V) (C : X → Finset V)
    (P : X → Prop) (Q : Y → Prop) (L : ℕ) (p : X × Y) :=
  ∑ S ∈ band V (64*L), summand x y C P Q L p.1 p.2 S

omit [Fintype X] [Fintype Y] in
theorem full_weight (W : Y → Finset V) :
    mass x y C P Q L = weighted x y C W P Q L scale unitFactor unitFactor := by
  ext
  simp [weighted,mass,kernel,masked,summand,unitFactor]

theorem flag_sq (p : Prop) : flag p ^ 2 = flag p := by by_cases h : p <;> simp [h]

def Factors (b : Factor V) := ∀ S T, |b S T| ≤ 1

omit [Fintype V] in
theorem unit_cap : Factors (unitFactor (V:=V)) := fun _ _ => by simp [unitFactor]

omit [Fintype V] in
theorem cut_cap (d : ℕ) : Factors (tailCut (V:=V) d) :=
  fun _ _ => by rw [tailCut,abs_of_nonneg (flag_nn _)]; exact flag_le _

structure Frame (x : X → Bit V) (y : Y → Bit V) (L : ℕ) : Prop where
  left : Orthogonal (band V (64*L)) (signs x)
  right : Orthogonal (band V (64*L)) (rare y)

variable [Nonempty X]

theorem Frame.weighted (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L) (lw : ∀ w, (W w).card ≤ L)
    {a : Finset V → ℝ} {A H : ℝ} (na : 0 ≤ A) (nh : 0 ≤ H)
    (ha : ∀ S, |a S| ≤ A) {b c : Factor V} (hb : Factors b) (hc : Factors c)
    (hh : avg (fun w => flag (Q w)) ≤ H^2) :
    avg (weighted x y C W P Q L a b c) ≤ (2:ℝ)^(276*L) * A * H := by
  have l (v : X) : (C v).card ≤ 64*L := (lc v).trans (by omega)
  have r (w : Y) : (W w).card ≤ 64*L := (lw w).trans (by omega)
  have e (S : Finset V) (s : S ∈ band V (64*L)) := mem_band.mp s
  have f : avg (fun v => flag (P v)^2) ≤ 1^2 := by
    simp only [flag_sq,one_pow]
    exact avg_upper fun _ => flag_le _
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

end

/-! ### Residual -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

def highScale (d : ℕ) (S : Finset V) := if d < S.card then scale S else 0

omit [Fintype V] in
theorem cut_scale (S T : Finset V) (d : ℕ) :
    scale S * tailCut d S T = highScale d S * tailCut d S T := by
  unfold highScale
  split
  · rfl
  next h =>
    have q : ¬d < S.card - T.card := by omega
    simp [tailCut,q]

omit [Fintype X] [Fintype Y] in
theorem cutResidual (U : X × Y → Finset V) (lu : ∀ p, (U p).card ≤ L)
    (hv : ∀ v w, P v → Q w → ∃ i ∈ U (v,w), ∀ S, i ∉ S →
      summand x y C P Q L v w (insert i S) = -summand x y C P Q L v w S)
    {b c : Factor V}
    (h : ∀ p : X × Y, ∀ S, tailCut (63*L) S (S ∩ U p) =
      b S (S ∩ C p.1) * c S (S ∩ W p.2)) :
    mass x y C P Q L = weighted x y C W P Q L (highScale (63*L)) b c := by
  funext p
  rcases p with ⟨v,w⟩
  by_cases a : P v
  · by_cases t : Q w
    · obtain ⟨i,u,q⟩ := hv v w a t
      have e := cut_sum u (lu (v,w)) q (63*L)
      rw [show L+63*L = 64*L by omega] at e
      refine e.trans ?_
      apply sum_congr rfl
      intro S _
      have g := cut_scale S (S ∩ U (v,w)) (63*L)
      rw [h] at g
      rw [h]
      simp only [summand,masked]
      linear_combination (flag (P v) * signs x S v * boost L S (S ∩ C v) *
        (flag (Q w) * rare y S w)) * g
    simp [mass,weighted,kernel,summand,masked,t]
  simp [mass,weighted,kernel,summand,masked,a]

omit [Fintype V] in
theorem high_bound (L : ℕ) (S : Finset V) : |highScale (63*L) S| ≤ rho (567*L) := by
  unfold highScale
  split
  next h =>
    rw [scale,abs_of_pos (rho_pos _)]
    exact rho_antitone (by omega)
  rw [abs_zero]
  exact (rho_pos _).le

variable [Nonempty X] [Nonempty Y]

theorem Frame.tail (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L) (lw : ∀ w, (W w).card ≤ L)
    {b c : Factor V} (hb : Factors b) (hc : Factors c) :
    avg (MonotoneClique.weighted x y C W P Q L (highScale (63*L)) b c) ≤ rho (291*L) := by
  have h : avg (fun w => flag (Q w)) ≤ 1^2 := by
    rw [one_pow]
    exact avg_upper fun _ => flag_le _
  refine (o.weighted (P:=P) lc lw (rho_pos _).le zero_le_one (high_bound L) hb hc h).trans_eq ?_
  rw [show 567*L = 276*L+291*L by omega,rho_add,← mul_assoc,rho_cancel,one_mul,mul_one]

omit [Nonempty Y] in
theorem Frame.main (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (hq : avg (fun w => flag (Q w)) ≤ rho (600*L)) :
    avg (mass x y C P Q L) ≤ rho (24*L) := by
  rw [full_weight (fun _ => ∅)]
  have h (S : Finset V) : |scale S| ≤ 1 := by
    rw [scale,abs_of_pos (rho_pos _)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [show 600*L = 300*L+300*L by omega,rho_add,← sq] at hq
  refine (o.weighted (P:=P) lc (W:=fun _ => ∅) (by simp) zero_le_one (rho_pos _).le h
    unit_cap unit_cap hq).trans_eq ?_
  rw [show 300*L = 276*L+24*L by omega,rho_add,mul_one,← mul_assoc,rho_cancel,one_mul]

end

/-! ### Bridge -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {C : X → Finset V}
    {W : Y → Finset V} {P : X → Prop} {Q : Y → Prop}

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
theorem Frame.integral (o : Frame x y L) (P : X → Prop) (C : X → Finset V) :
    avg (mass x y C P (fun _ => True) L) = avg (fun v => flag (P v)) := by
  rw [full_weight (fun _ => ∅),MonotoneClique.weighted,avg_kernel]
  have e : (∅ : Finset V) ∈ band V (64*L) := by simp
  rw [sum_eq_single_of_mem _ e]
  · unfold masked signs rare
    simp [unitFactor,boost,scale,rho]
  intro S s h
  have u := o.right.zero S s _ e h
  simp only [dot,show rare y ∅ = fun _ => 1 by ext; simp [rare],mul_one] at u
  unfold masked
  simp [unitFactor,u]

theorem Frame.missingLeft (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (hit : ∀ v, P v → holds (x v) (C v))
    (miss : ∀ v w, P v → Q w → ¬holds (y w) (C v)) :
    avg (mass x y C P Q L) ≤ rho (291*L) := by
  have u := cutResidual (x:=x) (y:=y) (C:=C) (W:=fun _ => ∅) (P:=P) (Q:=Q)
    (fun p => C p.1) (fun p => lc p.1) (b:=tailCut (63*L)) (c:=unitFactor)
  refine Eq.trans_le (congrArg avg (u ?_ (by simp [unitFactor])))
    (o.tail lc (by simp) (cut_cap _) unit_cap)
  intro v w a b
  have h := miss v w a b
  unfold holds at h
  push Not at h
  obtain ⟨i,hi,q⟩ := h
  exact ⟨i,hi,fun _ r => pair_left (lc v) hi (hit v a i hi) q r⟩

theorem Frame.missingRight (o : Frame x y L) (lc : ∀ v, (C v).card ≤ L)
    (lw : ∀ w, (W w).card ≤ L) (hit : ∀ v, P v → holds (x v) (C v))
    (found : ∀ w, Q w → holds (y w) (W w))
    (miss : ∀ v w, P v → Q w → ¬holds (x v) (W w)) :
    avg (mass x y C P Q L) ≤ rho (291*L) := by
  have u := cutResidual (x:=x) (y:=y) (C:=C) (W:=W) (P:=P) (Q:=Q)
    (fun p => W p.2) (fun p => lw p.2) (b:=unitFactor) (c:=tailCut (63*L))
  refine Eq.trans_le (congrArg avg (u ?_ (by simp [unitFactor])))
    (o.tail lc lw unit_cap (cut_cap _))
  intro v w a b
  have h := miss v w a b
  unfold holds at h
  push Not at h
  obtain ⟨i,hi,q⟩ := h
  exact ⟨i,hi,fun _ r => pair_right (fun t => q (hit v a i t)) q (found w b i hi) r⟩

omit [Nonempty X] [Nonempty Y] in
theorem mass_split (x : X → Bit V) (y : Y → Bit V) (C : X → Finset V)
    (P : X → Prop) (G F : Y → Prop) (L : ℕ) :
    avg (mass x y C P (fun _ => True) L) =
    avg (mass x y C P (fun w => G w ∧ ¬ F w) L) +
    avg (mass x y C P (fun w => ¬ G w) L) +
    avg (mass x y C P (fun w => G w ∧ F w) L) := by
  rw [← avg_add,← avg_add]
  congr 1
  funext p
  by_cases g : G p.2 <;> by_cases f : F p.2 <;> simp [mass,summand,g,f]

theorem three_parts (h : 0 < L) :
    rho (24*L) + rho (291*L) + rho (291*L) ≤ rho (20*L) := by
  have a : rho (291*L) ≤ rho (20*L+2) := rho_antitone (by omega)
  have b : rho (24*L) ≤ rho (20*L+2) := rho_antitone (by omega)
  have c : rho (20*L+2) = rho (20*L) * (1/4) := by rw [rho_add]; norm_num [rho]
  linarith [rho_pos (20*L)]

end

/-! ### Comparison -/

section
variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {m L : ℕ}
    {S T : Finset V} {x : X → Bit V} {y : Y → Bit V} {G F : Family V}

def Short (L : ℕ) (F : Family V) := ∀ S ∈ F, S.card ≤ L

def pick (F : Family V) (x : Bit V) : Finset V :=
  if h : seen F x then h.choose else ∅

omit [Fintype V] in
theorem pick_mem {z : Bit V} (h : seen F z) : pick F z ∈ F := by
  rw [pick,dif_pos h]
  exact h.choose_spec.1

omit [Fintype V] in
theorem pick_held (F : Family V) (z : Bit V) : holds z (pick F z) := by
  unfold pick
  split
  next h => exact h.choose_spec.2
  simp [holds]

omit [Fintype V] in
theorem Short.picked (h : Short L F) (z : Bit V) : (pick F z).card ≤ L := by
  by_cases e : seen F z
  · exact h _ (pick_mem e)
  simp [pick,e]

def extra (G F : Family V) (z : Bit V) := seen G z ∧ ¬seen F z

variable [Nonempty X] [Nonempty Y]

/-- Adaptive comparison of two width-bounded DNFs under a change of distribution. -/
theorem Frame.compare (o : Frame x y L) (lp : 0 < L) (g : Short L G) (f : Short L F)
    (loss : avg (fun w => flag (extra G F (y w))) ≤ rho (600*L)) :
    avg (fun v => flag (extra G F (x v))) ≤ rho (20*L) := by
  let C v := pick G (x v)
  let W w := pick F (y w)
  let P v := extra G F (x v)
  have a v : (C v).card ≤ L := g.picked _
  have b w : (W w).card ≤ L := f.picked _
  have h v : P v → holds (x v) (C v) := fun _ => pick_held _ _
  rw [← o.integral P C,mass_split x y C P (fun w => seen G (y w)) (fun w => seen F (y w))]
  refine le_trans (add_le_add (add_le_add (o.main a loss) (o.missingLeft a h ?_))
    (o.missingRight a b h (fun _ _ => pick_held _ _) ?_)) (three_parts lp)
  · exact fun v _ p q t => q ⟨C v,pick_mem p.1,t⟩
  exact fun _ w p q t => p.2 ⟨W w,pick_mem q.2,t⟩

end

/-! ### Duo -/

section
variable {V : Type} [Fintype V] {S T : Finset V} {m L : ℕ} {F G : Family V}

abbrev ColorPair := Hue × Hue
abbrev Duo (V : Type) := V → ColorPair
def blank (p : ColorPair) := p.1 ≠ 0 ∧ p.2 ≠ 0
def dual (p : Duo V) : Bit V := fun v => ¬blank (p v)
def shade (p : ColorPair) := rareBit (¬blank p)

theorem blankRate : avg (fun p => flag (blank p)) = ((2^20-1:ℝ)/2^20)^2 := by
  have e : avg (fun p : Hue => flag (p ≠ 0)) = (2^20-1:ℝ)/2^20 := by
    have w : (fun p : Hue => flag (p ≠ 0)) = fun p => 1 - flag (p = 0) := by
      ext p
      by_cases h : p = 0 <;> simp [h]
    rw [w,avg_sub,avg_const,avg_point,Fintype.card_fin]
    norm_num
  rw [avg_pair]
  simp only [blank,flag_and,avg_mul,avg_right,e,sq]

theorem shade_avg (f : ℝ → ℝ) :
    avg (fun p => f (shade p)) =
      f 512 + (f (-512/odds) - f 512) * ((2^20-1:ℝ)/2^20)^2 := by
  have r (p : ColorPair) :
      f (shade p) = f 512 + (f (-512/odds) - f 512) * flag (blank p) := by
    by_cases h : blank p <;> simp [shade,rareBit,h]
  simp_rw [r]
  rw [avg_add,avg_const,avg_mul,blankRate]

theorem shade_center : avg shade = 0 := by
  have r := shade_avg id
  norm_num [odds] at r
  exact r

theorem shade_square : avg (fun p => shade p * shade p) ≤ 1 := by
  rw [shade_avg (fun x => x*x)]
  norm_num [odds]

def onSet (S : Finset V) (v : V) (p : ColorPair) := if v ∈ S then shade p else (1:ℝ)

theorem unfold_rare (S : Finset V) (p : Duo V) :
    rare dual S p = ∏ v, onSet S v (p v) := by
  simp only [onSet,prod_ite_mem,univ_inter]
  rfl

theorem dot_rare (S T : Finset V) :
    dot (rare dual S) (rare dual T) = ∏ v, dot (onSet S v) (onSet T v) := by
  simp only [dot,unfold_rare,← prod_mul_distrib]
  exact avg_pi (fun v p => onSet S v p * onSet T v p)

theorem rare_orthogonal (E : Family V) : Orthogonal E (rare dual) where
  diag S _ := by
    rw [dot_rare]
    apply prod_le_one
    · exact fun _ _ => avg_nn fun _ => mul_self_nonneg _
    intro v _
    by_cases h : v ∈ S
    · simpa only [dot,onSet,if_pos h] using shade_square
    simp [dot,onSet,h]
  zero S _ T _ e := by
    rw [dot_rare]
    obtain ⟨v,h⟩ := not_forall.mp (mt Finset.ext e)
    apply prod_eq_zero (mem_univ v)
    by_cases u : v ∈ S <;> by_cases z : v ∈ T <;>
      simp [dot,onSet,u,z,shade_center] at h ⊢

end

/-! ### Exchange -/

section
variable {V : Type} [Fintype V] {S T : Finset V} {m L : ℕ} {F G : Family V}

abbrev Wash (V : Type) := V → Hue

def firstMask (p : Duo V) : Bit V := fun i => (p i).1 = 0

def exchange (f : V → Bool) (p : Duo V) (i : V) : ColorPair :=
  if f i then (p i).swap else p i

def needSwap (p : Duo V) (i : V) := decide ((p i).1 ≠ 0)

omit [Fintype V] in
theorem exchange_dual (f : V → Bool) (p : Duo V) : dual (exchange f p) = dual p := by
  ext i
  cases h : f i <;> simp [dual,blank,exchange,h,and_comm]

omit [Fintype V] in
theorem exchange_twice (f : V → Bool) : Function.Involutive (exchange f) := by
  intro p
  ext i <;> cases h : f i <;> simp [exchange,h]

omit [Fintype V] in
theorem exchange_holds {p : Duo V} {f : V → Bool}
    (h : holds (dual p) T) (r : ∀ i ∈ T, f i = needSwap p i) :
    holds (firstMask (exchange f p)) T := by
  intro i u
  rw [firstMask,exchange,r i u]
  by_cases a : (p i).1 = 0
  · simp [needSwap,a]
  have b := h i u
  simpa [needSwap,dual,blank,a] using b

def escapes (G F : Family V) (p : Duo V) := seen G (firstMask p) ∧ ¬seen F (dual p)

theorem exchange_rate (g : Short L G) (F : Family V) (p : Duo V) :
    rho L * flag (extra G F (dual p)) ≤
      avg (fun f => flag (escapes G F (exchange f p))) := by
  by_cases h : extra G F (dual p)
  · let T := pick G (dual p)
    rw [flag_yes h,mul_one]
    have u : rho T.card = avg (fun f : V → Bool => flag (∀ i ∈ T, f i = needSwap p i)) := by
      rw [prescribed]
      simp [rho]
    refine (rho_antitone (g _ (pick_mem h.1))).trans (u.le.trans (avg_mono (fun f => flag_mono ?_)))
    intro k
    exact ⟨⟨_,pick_mem h.1,exchange_holds (pick_held _ _) k⟩,by rw [exchange_dual]; exact h.2⟩
  rw [flag_no h,mul_zero]
  exact avg_nn fun _ => flag_nn _

theorem exchange_avg (g : Short L G) (F : Family V) :
    rho L * avg (fun p => flag (extra G F (dual p))) ≤
      avg (fun p => flag (escapes G F p)) := by
  rw [← avg_mul]
  refine (avg_mono (exchange_rate g F)).trans_eq ?_
  rw [avg_swap (fun p f => flag (escapes G F (exchange f p)))]
  have u (f : V → Bool) :
      avg (fun p => flag (escapes G F (exchange f p))) =
      avg (fun p => flag (escapes G F p)) :=
    avg_iso (Equiv.mk _ _ (exchange_twice f) (exchange_twice f)) _ _ (fun _ => rfl)
  simp only [u,avg_const]

end

/-! ### Petals -/

section
variable {V : Type} [Fintype V] {S T : Finset V} {m L : ℕ} {F G : Family V}

variable {R : ℕ}

def Sprouts (R L : ℕ) (F : Family V) (T : Finset V) :=
  ∃ (I : Type) (A : Finset I) (W : I → Finset V),
    A.Nonempty ∧ Spread R A W ∧ (∀ i ∈ A, (W i).card ≤ L) ∧
      ∀ i ∈ A, ∃ S ∈ F, S ⊆ T ∪ W i

def twin (y z : Wash V) : Duo V := fun i => (y i,z i)

omit [Fintype V] in
theorem twin_left (y z : Wash V) : mask 0 y ≤ dual (twin y z) :=
  fun _ h p => p.1 h

omit [Fintype V] in
theorem twin_right (y z : Wash V) : mask 0 z ≤ dual (twin y z) :=
  fun _ h p => p.2 h

theorem twin_avg (f : Duo V → ℝ) :
    avg f = avg (fun y => avg (fun z => f (twin y z))) := by
  rw [← avg_pair (fun p : Wash V × Wash V => f (twin p.1 p.2))]
  exact avg_iso ⟨fun p => (fun i => (p i).1,fun i => (p i).2),fun p => twin p.1 p.2,
    fun _ => rfl,fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem Sprouts.hit (s : Sprouts R L F T) (p : 0 < L) (r : 2^35 * L ≤ R) {y : Wash V}
    (h : holds (mask 0 y) T) :
    avg (fun z => flag (¬seen F (dual (twin y z)))) ≤ rho (648*L) := by
  obtain ⟨I,A,W,n,sp,l,sub⟩ := s
  refine le_trans (avg_mono ?_) (spread_hit sp n l p r)
  intro z
  apply flag_mono
  intro m a
  obtain ⟨i,u,g⟩ := a
  obtain ⟨S,v,b⟩ := sub i u
  apply m
  refine ⟨_,v,fun j w => ?_⟩
  rcases mem_union.mp (b w) with e|e
  · exact twin_left y z j (h _ e)
  exact twin_right y z j (g _ e)

theorem escape_price (a : ∀ T ∈ G, Sprouts R L F T) (p : 0 < L) (r : 2^35 * L ≤ R) :
    avg (fun q => flag (escapes G F q)) ≤ rho (648*L) := by
  rw [twin_avg]
  apply avg_upper
  intro y
  by_cases h : seen G (mask 0 y)
  · obtain ⟨T,u,v⟩ := h
    exact (avg_mono fun _ => flag_mono (fun e => e.2)).trans ((a T u).hit p r v)
  apply avg_upper
  intro z
  rw [flag_no (show ¬escapes G F (twin y z) from fun e => h e.1)]
  exact (rho_pos _).le

theorem witness_loss (g : Short L G) (a : ∀ T ∈ G, Sprouts R L F T)
    (p : 0 < L) (r : 2^35 * L ≤ R) :
    avg (fun q => flag (extra G F (dual q))) ≤ rho (600*L) := by
  apply le_of_mul_le_mul_left _ (rho_pos L)
  rw [← rho_add]
  exact (exchange_avg g F).trans ((escape_price a p r).trans (rho_antitone (by omega)))

theorem comparison {X : Type} [Fintype X] [Nonempty X] {x : X → Bit V}
    (o : Orthogonal (band V (64*L)) (signs x))
    (f : Short L F) (g : Short L G) (a : ∀ T ∈ G, Sprouts R L F T)
    (p : 0 < L) (r : 2^35 * L ≤ R) :
    avg (fun q => flag (extra G F (x q))) ≤ rho (20*L) :=
  Frame.compare ⟨o,rare_orthogonal _⟩ p g f (witness_loss g a p r)

end

end MonotoneClique

#print axioms MonotoneClique.full_weight
#print axioms MonotoneClique.flag_sq
#print axioms MonotoneClique.unit_cap
#print axioms MonotoneClique.cut_cap
#print axioms MonotoneClique.Frame.weighted
#print axioms MonotoneClique.cut_scale
#print axioms MonotoneClique.cutResidual
#print axioms MonotoneClique.high_bound
#print axioms MonotoneClique.Frame.tail
#print axioms MonotoneClique.Frame.main
#print axioms MonotoneClique.Frame.integral
#print axioms MonotoneClique.Frame.missingLeft
#print axioms MonotoneClique.Frame.missingRight
#print axioms MonotoneClique.mass_split
#print axioms MonotoneClique.three_parts
#print axioms MonotoneClique.pick_mem
#print axioms MonotoneClique.pick_held
#print axioms MonotoneClique.Short.picked
#print axioms MonotoneClique.Frame.compare
#print axioms MonotoneClique.blankRate
#print axioms MonotoneClique.shade_avg
#print axioms MonotoneClique.shade_center
#print axioms MonotoneClique.shade_square
#print axioms MonotoneClique.unfold_rare
#print axioms MonotoneClique.dot_rare
#print axioms MonotoneClique.rare_orthogonal
#print axioms MonotoneClique.exchange_dual
#print axioms MonotoneClique.exchange_twice
#print axioms MonotoneClique.exchange_holds
#print axioms MonotoneClique.exchange_rate
#print axioms MonotoneClique.exchange_avg
#print axioms MonotoneClique.twin_left
#print axioms MonotoneClique.twin_right
#print axioms MonotoneClique.twin_avg
#print axioms MonotoneClique.Sprouts.hit
#print axioms MonotoneClique.escape_price
#print axioms MonotoneClique.witness_loss
#print axioms MonotoneClique.comparison
