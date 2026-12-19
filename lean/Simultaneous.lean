import WitnessSampling

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Mix Four -/

section
variable {V : Type} [Fintype V]

def splat (p : Dye × Dye × Dye × Dye) :=
  p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2.1 = 0 ∨ p.2.2.2 = 0

theorem splat_rate : prob splat ≤ prob (fun x : Hue => x = 0) := by
  have h := prob_union' (fun p : Dye × Dye × Dye × Dye => p.1 = 0)
    (fun p => p.2.1 = 0 ∨ p.2.2.1 = 0 ∨ p.2.2.2 = 0)
  have h1 := prob_union' (fun p : Dye × Dye × Dye => p.1 = 0)
    (fun p => p.2.1 = 0 ∨ p.2.2 = 0)
  have h2 := prob_union' (fun p : Dye × Dye => p.1 = 0) (fun p => p.2 = 0)
  unfold prob splat at *
  refine h.trans ?_
  simp only [avg_pair,avg_const,avg_point,Fintype.card_fin] at h1 h2 ⊢
  norm_num [Dye,Hue] at *
  linarith

def fourMask (z : Splash V × Trio V) := blend (mask 0 z.1) (tripleMask z.2)

theorem four_chances (P : Bit (Bit V)) (m : Monotone P) :
    prob (fun z => P (fourMask z)) ≤ prob (fun z => P (mask (0 : Hue) z)) := by
  have e := compare_masks (fun v : Bit V => flag (¬P v))
    (fun _ _ u => flag_mono (mt (m u)))
    (fun _ => splat) (fun _ (y : Hue) => y=0) (fun _ => splat_rate)
  let d : (V → Dye × Dye × Dye × Dye) ≃ Splash V × Trio V :=
    ⟨fun x => (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2.1,fun i => (x i).2.2.2),
    fun y i => (y.1 i,y.2.1 i,y.2.2.1 i,y.2.2.2 i),fun _ => rfl,fun _ => rfl⟩
  rw [avg_iso d (fun y => flag (¬P (fun j => splat (y j)))) (fun z => flag (¬P (fourMask z))) (fun _ => rfl)] at e
  have l : prob (fun z => ¬P (mask (0 : Hue) z)) ≤ prob (fun z => ¬P (fourMask z)) := e
  rw [prob_else,prob_else] at l
  linarith

end

/-! ### Stream -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)

def fitsAll (D : Finset (Family V)) (z : Bit V) :=
  ∀ a : Wash V, z ≤ mask 0 a →
    prob (fun b : Wash V => ¬common D (dual (twin a b))) ≤ rho 12

def suits (k : ℕ) (D : Finset (Family V)) (y z : Bit V) :=
  ∃ S : Finset V, S.card ≤ k ∧ holds y S ∧ fitsAll D (fun i => i ∈ S ∨ z i)

def suitable (k : ℕ) (D : Finset (Family V)) (y : Bit V) :=
  prob (fun z : Splash V => ¬suits k D y (mask 0 z)) ≤ rho 12

variable {H : Y → Finset (Family V)}

def openList (H : Y → Finset (Family V)) (A : Finset Y) (z : Bit V) :=
  A.filter fun j => fitsAll (H j) z

def bulk (H : Y → Finset (Family V)) (A : Finset Y) (k : ℕ) (z : Bit V) :=
  plentiful (25*k) (openList H A z)

omit [Nonempty Y] in
theorem bulk_mono (H : Y → Finset (Family V)) (A : Finset Y) (k : ℕ) :
    Monotone (bulk H A k) := by
  intro x y h u
  refine le_trans u (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨b,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨b,fun a d => t a (h.trans d)⟩

include kp p in
omit [Nonempty X] in
theorem Window.liquid (b : plentiful d A) (e : d+3 ≤ 40*bitsFor k)
    (v : d+3 ≤ 18 ∨ 128 ≤ r) (u : ∀ i ∈ A, suitable k (H i) (y i)) :
    (1-2*rho 12)*gives r ≤ prob (fun z => bulk H A k (mask (0:Hue) z)) := by
  refine le_trans ?_ (four_chances _ (bulk_mono H A k))
  let f (j : Y) (z : Splash V) := suits k (H j) (y j) (mask 0 z)
  refine prob_mixed (fun z => A.card ≤ 2*(A.filter fun j => f j z).card)
    (f:=fun z w => bulk H A k (fourMask (z,w))) (portion b.exists f u)
    (by unfold gives yields;exact mul_nonneg (by norm_num) (mul_nonneg (rho_pos _).le (by norm_num))) ?_
  intro z h
  let L := A.filter fun j => f j z
  have j (i) : ∃ S : Finset V, i ∈ L →
      S.card ≤ k ∧ holds (y i) S ∧ fitsAll (H i) (fun v => v ∈ S ∨ mask 0 z v) := by
    by_cases l : i ∈ L
    · obtain ⟨S,a⟩ := (mem_filter.mp l).2
      exact ⟨S,fun _ => a⟩
    exact ⟨∅,fun t => (l t).elim⟩
  choose W w using j
  have g : plentiful (d+1) L := b.more h
  have t := p.flow kp (W:=W) (fun i t => (w i t).1) (fun i t => (w i t).2.1) g e v
  refine t.trans (prob_mono' ?_)
  intro m d
  refine le_trans d (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i a
  obtain ⟨l,q⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨(mem_filter.mp l).1,fun c h => (w i l).2.2 c (le_trans ?_ h)⟩
  exact fun j u => u.elim (fun u => Or.inr (q j u)) Or.inl

end

/-! ### Carried -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}

def carryList (H : Y → Finset (Family V)) (A : Finset Y) (z : Bit V) :=
  A.filter fun j => common (H j) z

def flooded (H : Y → Finset (Family V)) (A : Finset Y) (k : ℕ) (z : Duo V) :=
  plentiful (26*k) (carryList H A (dual z))

def flowRate (r : ℕ) := (1-2*rho 12)*gives r*(1-2*rho 12)

include kp p in
omit [Nonempty X] in
theorem Window.flood (b : plentiful d A) (e : d+3 ≤ 40*bitsFor k)
    (v : d+3 ≤ 18 ∨ 128 ≤ r) (u : ∀ i ∈ A, suitable k (H i) (y i)) :
    flowRate r ≤ prob (flooded H A k) := by
  unfold prob
  rw [twin_avg,← avg_pair (fun z : Wash V × Wash V => flag (flooded H A k (twin z.1 z.2)))]
  refine prob_mixed (f:=fun a b => flooded H A k (twin a b))
    _ (p.liquid kp b e v u) (by norm_num [rho]) ?_
  intro z hz
  let L := openList H A (mask 0 z)
  have l : plentiful (25*k) L := hz
  let f (i : Y) (a : Wash V) := common (H i) (dual (twin z a))
  have g := portion (r:=rho 12) l.exists f (fun i h => (mem_filter.mp h).2 z le_rfl)
  refine g.trans (prob_mono' ?_)
  intro a h
  have j : L.filter (fun i => f i a) ⊆ carryList H A (dual (twin z a)) :=
    fun _ t => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩
  exact le_trans (l.more h) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (by omega : 25*k+1 ≤ 26*k)) (card_le_card j))

theorem flow_low : rho 2950 ≤ flowRate 128 := by
  unfold flowRate gives yields
  rw [show 23*128 = 2944 from rfl,show 2950=2944+6 from rfl,rho_add]
  have h : rho 12 = 1/4096 := by norm_num [rho]
  rw [h, show rho 6 = 1/64 by norm_num [rho]]
  linarith only [rho_pos 2944]

theorem flow_high : (99:ℝ)/100 ≤ flowRate 0 := by norm_num [flowRate,gives,yields,rho]

end

/-! ### Density -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {P : X → Prop} {Q : Duo V → Prop} (o : Frame x (@dual V) k)
   {H : Y → Finset (Family V)}

def signalDensity (x : X → Bit V) (P : X → Prop) (k : ℕ) (z : Duo V) :=
  avg (fun i => mass x dual (fun _ => ∅) P (fun _ => True) k (i,z))

theorem weighted_density (P : Bit X) (Q : Bit (Duo V)) (k : ℕ) :
    avg (mass x dual (fun _ => ∅) P Q k) =
      avg (fun z => flag (Q z)*signalDensity x P k z) := by
  rw [avg_pair,avg_swap]
  apply congrArg avg
  funext z
  by_cases h : Q z <;> simp [signalDensity,mass,summand,h]

def bright (x : X → Bit V) (P : X → Prop) (k : ℕ) (z : Duo V) :=
  1-rho k ≤ signalDensity x P k z

include o in
theorem Frame.shadow (w : ∀ F ∈ D, Short k F) (n : D.card ≤ 2^(10*k))
    (h : ∀ i, common D (x i) → P i) :
    prob (fun z => common D (dual z) ∧ ¬bright x P k z) ≤ rho (280*k) := by
  let Q z := common D (dual z) ∧ ¬bright x P k z
  have a := o.split_fail Q (fun i => ¬P i) D w (fun _ t => t.1)
  have z : (fun i => ¬P i ∧ common D (x i)) = fun _ => False := by
    funext i
    exact propext (iff_false_intro fun c => c.1 (h i c.2))
  rw [z,show mass x dual (fun _ => ∅) (fun _ => False) Q k = fun _ => 0 from by
    ext; simp [mass,summand,masked],avg_const,zero_add] at a
  have b : mass x dual (fun _ => ∅) (fun _ => True) Q k =
      fun p => mass x dual (fun _ => ∅) P Q k p +
        mass x dual (fun _ => ∅) (fun i => ¬P i) Q k p := by
    funext i
    by_cases e : P i.1 <;> simp [mass,summand,masked,e]
  have g : prob Q = avg (mass x dual (fun _ => ∅) P Q k) +
      avg (mass x dual (fun _ => ∅) (fun i => ¬P i) Q k) := by
    rw [← o.receive Q,b,avg_add]
  have c : avg (mass x dual (fun _ => ∅) P Q k) ≤ (1-rho k)*prob Q := by
    rw [weighted_density,prob,← avg_mul]
    apply avg_mono
    intro z
    by_cases u : Q z
    · rw [flag_yes u,one_mul,mul_one]
      exact le_of_not_ge u.2
    simp [flag_no u]
  have e : (D.card:ℝ)*rho (291*k) ≤ rho k*rho (280*k) := by
    refine (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ 2^(10*k) from by exact_mod_cast n)
      (rho_pos _).le).trans_eq ?_
    rw [show 291*k=10*k+(k+280*k) by omega,rho_add,← mul_assoc,rho_cancel,one_mul,rho_add]
  apply le_of_mul_le_mul_left _ (rho_pos k)
  change _*prob Q ≤ _
  linarith only [a,c,g,e]

end

/-! ### Area -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {P : X → Prop} {Q : Duo V → Prop} (o : Frame x (@dual V) k)
   {H : Y → Finset (Family V)}

include o in
theorem Frame.area (w : ∀ j ∈ A, ∀ F ∈ H j, Short k F)
    (n : ∀ j ∈ A, (H j).card ≤ 2^(10*k)) (h : ∀ j ∈ A, ∀ i, common (H j) (x i) → P i) :
    prob (flooded H A k) ≤ prob (bright x P k) + rho (254*k) := by
  let Q (z) := flooded H A k z ∧ ¬bright x P k z
  let R (z) (j) := common (H j) (dual z) ∧ ¬bright x P k z
  have f (z) : (Fintype.card Y : ℝ) * flag (Q z) ≤ 2^(26*k) * ∑ j ∈ A, flag (R z j) := by
    rw [count_flags]
    by_cases e : Q z
    · rw [flag_yes e,mul_one]
      have t : carryList H A (dual z) ⊆ A.filter (R z) := by
        intro i u
        exact mem_filter.mpr ⟨(mem_filter.mp u).1,(mem_filter.mp u).2,e.2⟩
      norm_cast
      refine le_trans (le_trans (show Fintype.card Y ≤ 2^(26*k)*(carryList H A (dual z)).card
        from e.1) (Nat.mul_le_mul_left _ (card_le_card t))) (le_of_eq ?_)
      congr 2
      ext; simp
    rw [flag_no e,mul_zero];positivity
  have v : prob Q ≤ rho (254*k) := by
    have a := avg_mono f
    rw [avg_mul,avg_mul,avg_sum] at a
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Y by positivity)
    refine a.trans ?_
    have s : ∑ j ∈ A, prob (fun z => R z j) ≤ ∑ _j ∈ A, rho (280*k) :=
      sum_le_sum (fun i e => o.shadow (w i e) (n i e) (h i e))
    rw [sum_const,nsmul_eq_mul] at s
    refine (mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 2^(26*k))).trans ?_
    rw [show 280*k=26*k+254*k by omega,rho_add,mul_left_comm,← mul_assoc _ (rho (26*k)),
      rho_cancel,one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (rho_pos _).le
  have e (z) : flooded H A k z → bright x P k z ∨ Q z := fun g =>
    or_iff_not_imp_left.mpr (fun l => ⟨g,l⟩)
  exact (prob_mono' e).trans ((prob_union' _ _).trans (add_le_add le_rfl v))

end

/-! ### Deluge -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {P : X → Prop} {Q : Duo V → Prop} (o : Frame x (@dual V) k)
   {H : Y → Finset (Family V)}

include o in
omit [Nonempty X] in
theorem Frame.leading {b : ℝ} (g0 : 0 ≤ b) (hp : prob P ≤ b^2) (Q : Duo V → Prop) :
    avg (mass x dual (fun _ => ∅) P Q k) ≤ b := by
  let g (S : Finset V) (i : X) := flag (P i)*signs x S i
  let h (S : Finset V) (j : Duo V) := flag (Q j)*rare dual S j
  have e : mass x dual (fun _ => ∅) P Q k = kernel (band V (64*k)) scale g h := by
    ext
    simp [mass,kernel,summand,masked,boost,g,h]
  rw [e]
  refine (bound_kernel (A:=1) (B:=b) (D:=1) zero_le_one g0
    zero_le_one ?_ ?_ ?_).trans_eq (by ring)
  · intro S _
    rw [scale,abs_of_pos (rho_pos _)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · refine (o.left.bessel (fun i => flag (P i))).trans ?_
    simp only [flag_sq]
    exact hp
  refine (o.right.bessel (fun j => flag (Q j))).trans ?_
  simp only [flag_sq]
  rw [one_pow]
  exact avg_upper fun _ => flag_le _


include o in
theorem Frame.deluge {b : ℝ} (g : 0 ≤ b) (hp : prob P ≤ b^2)
    (w : ∀ j ∈ A, ∀ F ∈ H j, Short k F)
    (n : ∀ j ∈ A, (H j).card ≤ 2^(10*k)) (h : ∀ j ∈ A, ∀ i, common (H j) (x i) → P i) :
    prob (flooded H A k) ≤ b + 2*rho k := by
  have q := o.area w n h
  have a := o.leading g hp (bright x P k)
  rw [weighted_density] at a
  have c (z) : flag (bright x P k z) - rho k ≤ flag (bright x P k z)*signalDensity x P k z := by
    by_cases v : bright x P k z
    · rw [flag_yes v,one_mul]
      exact v
    rw [flag_no v,zero_mul]
    exact sub_le_self _ (rho_pos _).le
  have u := (avg_mono c).trans a
  rw [avg_sub,avg_const] at u
  change prob (bright x P k)-rho k ≤ b at u
  linarith only [q,u,rho_antitone (by omega : k ≤ 254*k)]

include p kp in
theorem Window.deliver {b : ℝ} (u : 0 ≤ b) (h : plentiful d A) (e : d+3 ≤ 40*bitsFor k)
    (v : d+3 ≤ 18 ∨ 128 ≤ r) (g : ∀ i ∈ A, suitable k (H i) (y i))
    (w : ∀ j ∈ A, ∀ F ∈ H j, Short k F)
    (n : ∀ j ∈ A, (H j).card ≤ 2^(10*k)) (t : ∀ j ∈ A, ∀ i, common (H j) (x i) → P i)
    (l : b + 2*rho k < flowRate r) : b^2 < prob P := by
  by_contra! z
  have sub : band V (64*k) ⊆ band V (64*(2*k)) := fun _ h =>
    mem_band.mpr ((mem_band.mp h).trans (by omega))
  have a : Frame x (@dual V) k := ⟨⟨fun _ h => p.orth.diag _ (sub h),
    fun _ h _ t => p.orth.zero _ (sub h) _ (sub t)⟩,rare_orthogonal _⟩
  exact l.not_ge ((p.flood kp h e v g).trans (a.deluge u z w n t))

end

end MonotoneClique

#print axioms MonotoneClique.splat_rate
#print axioms MonotoneClique.four_chances
#print axioms MonotoneClique.bulk_mono
#print axioms MonotoneClique.Window.liquid
#print axioms MonotoneClique.Window.flood
#print axioms MonotoneClique.flow_low
#print axioms MonotoneClique.flow_high
#print axioms MonotoneClique.weighted_density
#print axioms MonotoneClique.Frame.shadow
#print axioms MonotoneClique.Frame.area
#print axioms MonotoneClique.Frame.leading
#print axioms MonotoneClique.Frame.deluge
#print axioms MonotoneClique.Window.deliver
