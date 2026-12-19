import MixedModel
import SmallCores
import WideCircuits

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Route Checks -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

omit [Nonempty X] [Nonempty Y] in
theorem Window.narrow (p : Window x y k) : Test x y (forceRate k) k :=
  ⟨fun _ h => p.test.spread _ (by omega),p.orth,p.start,by unfold forceRate;omega⟩

def carriesTest (x : X → Bit V) (y : Y → Bit V) (f R : Bit (Bit V)) (D : Finset (Family V))
    (P : Bit Y) (N : Bit X) :=
  ∀ j, ¬P j → R (y j) → f (y j) → ∀ i, ¬N i →
    common (D.filter fun F => seen F (y j)) (x i) → f (x i)

include p in
theorem route.checks (u : route query k M s m R) (a : tells M f) :
    ∃ D P N, (D : Finset (Family V)).card ≤ m+1 ∧ (∀ F ∈ D, Short k F) ∧
      prob P ≤ s*rho (4*k) ∧ prob N ≤ s*rho (4*k) ∧ carriesTest x y f R D P N := by
  obtain ⟨B,n,L,h,e,g,w,z⟩ := u.output a
  obtain ⟨P,N,l,r,v⟩ := h.approx p.narrow (by unfold forceRate;omega)
  have b (i : Bit (Bit V)) : ∃ F, i ∈ L → Short k F ∧
      (∀ j, ¬P j → i (y j) → seen F (y j)) ∧ (∀ j, ¬N j → seen F (x j) → i (x j)) := by
    by_cases j : i ∈ L
    · obtain ⟨d,t,q,o⟩ := w _ j
      obtain ⟨_,m,g,h⟩ := v d t
      obtain ⟨F,b,c⟩ := m.cut q
      exact ⟨F,fun _ => ⟨b,fun _ u a => (c _).mpr (((o _).mp a).trans (g _ u)),
        fun _ u a => (o _).mpr (((c _).mp a).trans (h _ u).1)⟩⟩
    exact ⟨∅,fun h => (j h).elim⟩
  choose F t using b
  refine ⟨L.image F,P,N,card_image_le.trans g,?_,
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (rho_pos _).le),
    r.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (rho_pos _).le),?_⟩
  · intro U u
    obtain ⟨i,h,rfl⟩ := mem_image.mp u
    exact (t i h).1
  intro j a b c i d e
  refine z _ b c _ (fun q l g => (t q l).2.2 i d (e (F q) ?_))
  exact mem_filter.mpr ⟨mem_image_of_mem F l,(t q l).2.1 _ a g⟩

end

/-! ### Rarity -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}

variable [Fintype I]

omit [Nonempty Y] in
theorem route_error (g : Fintype.card I ≤ 2^k) (l : s ≤ 2^k)
    (P : I → Bit Y) (a : ∀ i, prob (P i) ≤ s*rho (4*k)) :
    prob (fun j => ∃ i ∈ univ, P i j) ≤ rho (2*k) := by
  have t := (avg_union univ fun j i => P i j).trans (sum_le_sum (fun i _ => a i))
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc] at t
  have h : (Fintype.card I:ℝ)*s ≤ 2^(2*k) := by
    rw [two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul g l
  refine t.trans ((mul_le_mul_of_nonneg_right h (rho_pos _).le).trans_eq ?_)
  rw [show 4*k = 2*k+2*k by omega,rho_add,← mul_assoc,rho_cancel,one_mul]

theorem plentiful.group (b : plentiful d A) (l : d ≤ k)
    (z : Fintype.card I ≤ 2^k) (f : Y → I) :
    ∃ i, plentiful (2*k) (A.filter fun j => f j = i) := by
  have : Nonempty I := Nonempty.map f inferInstance
  obtain ⟨i,_,u⟩ := exists_max_image univ
    (fun i => (A.filter fun j => f j = i).card) univ_nonempty
  have t := sum_le_sum u
  rw [← card_eq_sum_card_fiberwise (f:=f) (s:=A) (t:=univ)
    (fun _ _ => mem_univ _),sum_const,smul_eq_mul,card_univ] at t
  refine ⟨i,le_trans b ((Nat.mul_le_mul_left _ t).trans ?_)⟩
  rw [← mul_assoc,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) z)

theorem plentiful.of_prob {P : Bit Y} (e : rho d ≤ prob P) :
    plentiful d (univ.filter P) := by
  have n : (0:ℝ) < Fintype.card Y := by positivity
  rw [prob,avg,count_flags,rho,div_pow,one_pow,div_le_div_iff₀ (by positivity) n,one_mul,
    mul_comm] at e
  unfold plentiful
  exact_mod_cast e

end

/-! ### Route Pools -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

include p kp in
theorem Window.pools (h : Mixed query t M s m c) (a : tells M f) (l : t ≤ k)
    (q : s ≤ 2^k) (u : 2^48*m ≤ k^2) :
    ∃ H : Y → Finset (Family V), ∃ P N, prob P ≤ rho (2*k) ∧ prob N ≤ rho (2*k) ∧
      (∀ j, ∀ F ∈ H j, Short k F) ∧ (∀ j, (H j).card ≤ 2^(10*k)) ∧
      (∀ j, ¬P j → f (y j) → ∀ i, common (H j) (x i) → f (x i) ∨ N i) ∧
      ∀ A : Finset Y, plentiful k A → ∃ j ∈ A, suitable k (H j) (y j) := by
  obtain ⟨I,b,R,d,a1,a2,r,w⟩ := h.routes l
  choose D P N n g e v j using fun i => (w i).checks p a
  have t0 : d ≤ k := Nat.le_of_mul_le_mul_left
    (a2.trans (by rw [← sq];omega)) (by omega)
  have o := a1.trans_le (Nat.pow_le_pow_right (by decide) t0)
  choose i hi using fun j => r (y j)
  let H (j) := (D (i j)).filter fun F => seen F (y j)
  have m0 : 2^40*(m+1) ≤ k^2 := by
    have t := Nat.pow_le_pow_left kp 2
    omega
  have sub (j) : H j ⊆ D (i j) := filter_subset _ _
  refine ⟨H,_,_,route_error o q P e,route_error o q N v,fun j F d => g _ _ (sub j d),?_,?_,?_⟩
  · intro j
    have z : k^2 ≤ 2^(10*k) := by
      have t := Nat.pow_le_pow_left (show k < 2^k from Nat.lt_two_pow_self).le 2
      rw [← pow_mul] at t
      exact t.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (card_le_card (sub j)).trans ((n _).trans (by omega))
  · intro a b h x t
    exact or_iff_not_imp_right.mpr fun u => j _ _ (fun a' => b ⟨_,mem_univ _,a'⟩)
      (hi a) h _ (fun a' => u ⟨_,mem_univ _,a'⟩) t
  intro A y0
  obtain ⟨r,c⟩ := y0.group le_rfl o i
  have u0 (j) (h : j ∈ A.filter fun j => i j = r) : H j ⊆ D r :=
    (mem_filter.mp h).2 ▸ sub j
  obtain ⟨j,t,l⟩ := p.payer kp c u0 (fun _ _ _ a => (mem_filter.mp a).2) (g r)
    ((Nat.mul_le_mul_left _ (n r)).trans m0)
  exact ⟨_,(mem_filter.mp t).1,l⟩

end

/-! ### Mixed Rise -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

include p kp in
theorem Window.increase {b : ℝ} (h : Mixed query t M s m c) (a : tells M f) (l : t ≤ k)
    (q : s ≤ 2^k) (u : 2^48*m ≤ k^2) (e : d+5 ≤ 40*bitsFor k)
    (v : d+5 ≤ 18 ∨ 128 ≤ r) (n : 0 ≤ b)
    (j : b + 2*rho k < flowRate r) (t0 : rho d ≤ prob (fun j => f (y j))) :
    b^2 < prob (fun i => f (x i)) + rho (2*k) := by
  obtain ⟨H,P,N,b1,b2,w,g,z,o⟩ := p.pools kp h a l q u
  let Q (j) := ¬P j ∧ f (y j)
  let A := univ.filter Q
  have b0 : d+2 ≤ k := by
    obtain ⟨a,b⟩ := rain_size kp
    nlinarith only [a,b,e]
  have y0 : plentiful (d+1) A := by
    have aux : rho (d+1) ≤ prob Q → plentiful (d+1) A := by
      intro h
      convert plentiful.of_prob (P:=Q) h using 1
      ext; simp [A]
    apply aux
    have a := t0.trans (prob_bound (P:=P) (g:=Q) fun i h u => ⟨h,u⟩)
    have c0 := b1.trans (rho_antitone (by omega : d+1 ≤ 2*k))
    rw [rho_add,show rho 1=1/2 by norm_num [rho]] at c0 ⊢
    linarith only [a,c0]
  let G (j) := suitable k (H j) (y j)
  have y1 : plentiful (d+2) (A.filter G) := by
    apply y0.more
    apply half_all
    intro J _ a
    exact o _ ((y0.more a).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b0)))
  exact (p.deliver kp n y1 e v (fun _ h => (mem_filter.mp h).2)
    (fun _ _ => w _) (fun _ _ => g _) (fun i h =>
      let l : Q i := (mem_filter.mp (mem_filter.mp h).1).2
      z i l.1 l.2) j).trans_le ((prob_union' _ _).trans (add_le_add le_rfl b2))

end

/-! ### Mixed Gap -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

theorem triple_rho (d : ℕ) : 3*rho (d+2) < rho d := by
  rw [rho_add,show rho 2=1/4 by norm_num [rho]]
  linarith only [rho_pos d]

include p kp in
theorem Window.cold (h : Mixed query t M s m c) (a : tells M f) (l : t ≤ k)
    (q : s ≤ 2^k) (u : 2^48*m ≤ k^2)
    (n : prob (fun i => f (x i)) < rho 8192) :
    prob (fun i => f (y i)) ≤ rho (24*bitsFor k) := by
  by_contra! g
  have b := (rain_size kp).1
  have d : rho 2952 + 2*rho k < flowRate 128 := by
    have y := (triple_rho 2950).trans_le flow_low
    linarith only [y,rho_antitone (by omega : 2952 ≤ k)]
  have z := p.increase kp h a l q u (by omega) (.inr le_rfl) (rho_pos _).le d g.le
  rw [sq,← rho_add] at z
  have a1 := rho_antitone (by omega : 2952+2952+2 ≤ 2*k)
  have a2 := rho_antitone (by decide : 2952+2952+2 ≤ 8192)
  linarith only [z,a1,n.trans_le a2,triple_rho (2952+2952),rho_pos (2952+2952+2)]

include p kp in
theorem Window.restricted_gap (h : Mixed query t M s m c) (a : tells M f) (l : t ≤ k)
    (q : s ≤ 2^k) (u : 2^48*m ≤ k^2) :
    prob (fun i => f (y i)) - prob (fun i => f (x i)) ≤ 1/8 := by
  have b := (rain_size kp).1
  have v : prob (fun i => f (y i)) ≤ 1 := avg_upper fun _ => flag_le _
  by_cases e : rho 5 ≤ prob (fun i => f (y i))
  · have d : (19:ℝ)/20 + 2*rho k < flowRate 0 := by
      have j := rho_antitone (by omega : 8 ≤ k)
      rw [show rho 8=1/256 by norm_num [rho]] at j
      linarith only [j,flow_high]
    have z := p.increase kp h a l q u (by omega) (.inl (by decide)) (by norm_num) d e
    have j := rho_antitone (by omega : 8 ≤ 2*k)
    rw [show rho 8=1/256 by norm_num [rho]] at j
    linarith only [v,z,j]
  have r : 0 ≤ prob (fun i => f (x i)) := avg_nn fun _ => flag_nn _
  rw [show rho 5=1/32 by norm_num [rho]] at e
  linarith only [r,e]

end

end MonotoneClique

#print axioms MonotoneClique.Window.narrow
#print axioms MonotoneClique.route.checks
#print axioms MonotoneClique.route_error
#print axioms MonotoneClique.plentiful.group
#print axioms MonotoneClique.plentiful.of_prob
#print axioms MonotoneClique.Window.pools
#print axioms MonotoneClique.Window.increase
#print axioms MonotoneClique.triple_rho
#print axioms MonotoneClique.Window.cold
#print axioms MonotoneClique.Window.restricted_gap
