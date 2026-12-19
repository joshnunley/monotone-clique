import Transcript
import MixedModel

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Power Ports -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}
variable [Fintype E] {g G : E → Bit V → ℝ} {q : E → ℝ} {h : Bit (Bit E)}

def gain (x : X → Bit V) (c : Bit V → ℝ) := avg (fun i => c (x i) - c ⊥)

omit [Fintype V] in
theorem Mixed.rising (w : Mixed query t M s m c) : Monotone c ∧ ∀ f ∈ M, Monotone f := by
  induction w with
  | start =>
    refine ⟨monotone_const,?_⟩
    rintro _ (⟨i,rfl⟩|⟨a,rfl⟩)
    · exact fun _ _ d => flag_mono (d i)
    exact monotone_const
  | real _ _ z u ih =>
    refine ⟨ih.1,?_⟩
    rintro _ (rfl|h)
    · exact fun _ _ d => u (fun i => ih.2 _ (z i) d)
    exact ih.2 _ h
  | @special M s m c E _ g q h _ z u ih =>
    have a (i) := ih.2 _ (z i)
    refine ⟨fun _ _ d => add_le_add (ih.1 d) (sum_le_sum fun i _ =>
      flag_mono (fun r => le_trans r (a i d))),?_⟩
    rintro _ (rfl|v)
    · exact fun _ _ d => flag_mono (u (fun i r => le_trans r (a i d)))
    exact ih.2 _ v

omit [Fintype V] [Nonempty X] in
theorem gain_nonneg (l : Monotone c) : 0 ≤ gain x c :=
  avg_nn fun _ => sub_nonneg.mpr (l bot_le)

omit [Fintype V] [Nonempty X] in
theorem gain_add (x : X → Bit V) (c d : Bit V → ℝ) :
    gain x (fun v => c v + d v) = gain x c + gain x d := by
  unfold gain
  simp_rw [add_sub_add_comm (c _) (d _) (c ⊥) (d ⊥)]
  exact avg_add _ _

def hotSet (x : X → Bit V) (g : E → Bit V → ℝ) (q : E → ℝ) :=
  univ.filter fun i => ¬compareAt g q ⊥ i ∧
    rho 8192 ≤ prob (fun j => compareAt g q (x j) i)

omit [Fintype V] [Nonempty X] in
theorem hot_paid (a : ∀ i, Monotone (g i)) (q : E → ℝ) :
    ((hotSet x g q).card:ℝ) * rho 8192 ≤ gain x (loadAt g q) := by
  let d (i) (v) := flag (compareAt g q v i)
  have e : gain x (loadAt g q) = ∑ i, gain x (d i) := by
    unfold gain loadAt
    simp_rw [← sum_sub_distrib]
    exact avg_sum _ _
  rw [e]
  have n (i) : Monotone (d i) := fun _ _ l => flag_mono (fun r => le_trans r (a i l))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (hotSet x g q))
    (fun i _ _ => gain_nonneg (n i)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i l => ?_
  obtain ⟨_,u,w⟩ := mem_filter.mp l
  unfold gain d
  simp_rw [flag_no u, sub_zero]
  exact w

end

/-! ### Lift Gate -/

section
variable {E V : Type} {g G : E → Bit V → ℝ} {q : E → ℝ} {h : Bit (Bit E)}

def extendBits (a : Bit E) (L : Finset E) (b : Bit ↥L) : Bit E :=
  fun i => a i ∨ ∃ j : ↥L, j.val = i ∧ b j

theorem extendBits_mono (a : Bit E) (L : Finset E) : Monotone (extendBits a L) := by
  intro f g l i t
  rcases t with h|⟨j,rfl,u⟩
  · exact Or.inl h
  exact Or.inr ⟨j,rfl,l _ u⟩

def liftFn (a : Bit E) (L : Finset E) (h : Bit (Bit E)) := h ∘ extendBits a L

def clipped (g G : E → Bit V → ℝ) (q : E → ℝ) (h : Bit (Bit E)) (L : Finset E) :=
  booleanGate (fun i : ↥L => G i.val) (fun i => q i.val)
    (liftFn (compareAt g q ⊥) L h)

theorem clip_le (a : ∀ i, Monotone (g i)) (b : ∀ i, G i ≤ g i) (u : Monotone h)
    (q : E → ℝ) (L : Finset E) : clipped g G q h L ≤ booleanGate g q h := by
  intro z
  apply flag_mono
  apply u
  intro i e
  rcases e with c|⟨i,rfl,c⟩
  · exact le_trans c (a i bot_le)
  exact le_trans c (b _ z)

theorem clip_ge {z : Bit V} (b : ∀ i, g i z ≤ G i z) (u : Monotone h)
    (q : E → ℝ) (L : Finset E)
    (j : ∀ i, compareAt G q z i → compareAt g q ⊥ i ∨ i ∈ L) :
    booleanGate g q h z ≤ clipped g G q h L z := by
  apply flag_mono
  apply u
  intro i e
  have l : compareAt G q z i := le_trans e (b i)
  rcases j i l with d|d
  · exact Or.inl d
  exact Or.inr ⟨⟨i,d⟩,rfl,l⟩

end

/-! ### Cold Ports -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}
variable [Fintype E] {g G : E → Bit V → ℝ} {q : E → ℝ} {h : Bit (Bit E)}

def lowPower (x : X → Bit V) (k : ℕ) (c : Bit V → ℝ) :=
  gain x c ≤ rho 8300*(k:ℝ)^2

omit [Nonempty X] [Fintype V] in
theorem lowPower.pays (h : lowPower x k c) (a : (m:ℝ)*rho 8192 ≤ gain x c) :
    2^48*m ≤ k^2 := by
  have y := (a.trans h).trans (mul_le_mul_of_nonneg_right
    (rho_antitone (by decide : 8192+48 ≤ 8300)) (sq_nonneg (k:ℝ)))
  rw [rho_add, mul_assoc, mul_comm (m:ℝ)] at y
  have z := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left y (rho_pos _)) (show (0:ℝ) ≤ 2^48 by positivity)
  rw [← mul_assoc,rho_cancel,one_mul] at z
  exact_mod_cast z

def missedAt (x : X → Bit V) (g G : E → Bit V → ℝ) (q : E → ℝ) (z : Bit V) (i : E) :=
  ¬compareAt g q ⊥ i ∧ i ∉ hotSet x g q ∧ compareAt G q z i

include p kp in
theorem Window.missed (h : Mixed query t M s m c) (a : ∀ i, G i ∈ M) (e : ∀ i, G i ≤ g i)
    (q : E → ℝ) (l : t ≤ k) (j : s ≤ 2^k) (u : 2^48*m ≤ k^2) :
    prob (fun v => ∃ i ∈ univ, missedAt x g G q (y v) i) ≤
      Fintype.card E * rho (24*bitsFor k) := by
  refine (avg_union univ (fun j i => missedAt x g G q (y j) i)).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  by_cases b : ¬compareAt g q ⊥ i ∧ i ∉ hotSet x g q
  · have v : prob (fun j => compareAt G q (x j) i) < rho 8192 := by
      apply lt_of_not_ge
      intro t
      exact b.2 (mem_filter.mpr ⟨mem_univ _,b.1,t.trans
        (prob_mono' fun j d => le_trans d (e i _))⟩)
    exact (prob_mono' (P:=fun j => missedAt x g G q (y j) i) (fun j a => a.2.2)).trans
      (p.cold kp h ⟨_,a i,q i,fun _ => Iff.rfl⟩ l j u v)
  have n (v) : ¬missedAt x g G q (y v) i := fun r => b ⟨r.1,r.2.1⟩
  simp_rw [flag_no (n _),avg_const]
  exact (rho_pos _).le

end

/-! ### Pruning -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

def trimmed (x : X → Bit V) (y : Y → Bit V) (k t : ℕ) (M : Set (Bit V → ℝ))
    (s m : ℕ) (c : Bit V → ℝ) :=
  ∃ M' w c' P, Mixed query t M' s w c' ∧ (w:ℝ)*rho 8192 ≤ gain x c ∧
    prob P ≤ m*rho (24*bitsFor k) ∧
    ∀ g ∈ M, ∃ G ∈ M', G ≤ g ∧ ∀ i, ¬P i → g (y i) ≤ G (y i)

include p kp in
theorem Window.trim (l : t ≤ k) (h : Mixed query t M s m c) (a : s ≤ 2^k)
    (b : lowPower x k c) : trimmed x y k t M s m c := by
  induction h with
  | start =>
    refine ⟨_,_,_,fun _ => False,.start,?_,?_,fun _ e => ⟨_,e,le_rfl,fun _ _ => le_rfl⟩⟩
    · simpa only [Nat.cast_zero,zero_mul] using (gain_nonneg (x:=x)
        (monotone_const : Monotone (fun _ : Bit V => (0:ℝ))))
    simp [prob,avg_const]
  | @real M s m c E _ g u h n e r ih =>
    obtain ⟨M',w,c',P,h',t',b',j⟩ := ih (by omega) b
    choose G o d z using fun i => j _ (e i)
    refine ⟨_,_,_,P,h'.real n o r,t',b',?_⟩
    rintro _ (rfl|v)
    · exact ⟨_,Set.mem_insert _ _,fun a => r (fun i => d i a),
        fun i t => r (fun j => z j _ t)⟩
    obtain ⟨g,s,j⟩ := j _ v
    exact ⟨_,Set.mem_insert_of_mem _ s,j⟩
  | @special M s m c E _ g q u h e r ih =>
    let L := hotSet x g q
    have z (i) : Monotone (g i) := h.rising.2 _ (e i)
    have j : (L.card:ℝ)*rho 8192 ≤ gain x (loadAt g q) := hot_paid z q
    unfold lowPower at b
    rw [gain_add] at b
    have t0 : lowPower x k c := le_trans (le_add_of_nonneg_right
      ((mul_nonneg (Nat.cast_nonneg _) (rho_pos _).le).trans j)) b
    obtain ⟨M',w,c',P,h',t',b',m'⟩ := ih (by omega) t0
    choose G o d y' using fun i => m' _ (e i)
    have f := p.missed kp h' o d q l (by omega) (t0.pays t')
    have hm : Monotone (liftFn (compareAt g q ⊥) L u) :=
      r.comp (extendBits_mono _ _)
    let Q (a) := P a ∨ ∃ i ∈ univ, missedAt x g G q (y a) i
    refine ⟨_,_,_,Q,h'.special (q:=fun i : ↥L => q i.val) (fun i => o i.val) hm,?_,?_,?_⟩
    · rw [gain_add,Nat.cast_add,Fintype.card_coe,add_mul]
      exact add_le_add t' j
    · rw [Nat.cast_add,add_mul]
      exact (prob_union' _ _).trans (add_le_add b' f)
    rintro _ (rfl|v)
    · refine ⟨clipped g G q u L,Set.mem_insert _ _,clip_le z d r q L,fun i e => ?_⟩
      refine clip_ge (fun t => y' t _ (not_or.mp e).1) r q L ?_
      intro j s
      exact or_iff_not_imp_left.mpr fun m => by
        by_contra n
        exact (not_or.mp e).2 ⟨j,mem_univ _,m,n,s⟩
    obtain ⟨_,t,a,v⟩ := m' _ v
    exact ⟨_,Set.mem_insert_of_mem _ t,a,fun _ b => v _ (not_or.mp b).1⟩

end

/-! ### Trimmed Cost -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

include kp in
theorem pruned_cost (h : m ≤ k^16) :
    (m:ℝ)*rho (24*bitsFor k) ≤ 1/32 := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have u := h.trans (Nat.pow_le_pow_left t.le 16)
  rw [← pow_mul,mul_comm _ 16] at u
  have q : (m:ℝ) ≤ 2^(16*bitsFor k) := by exact_mod_cast u
  refine (mul_le_mul_of_nonneg_right q (rho_pos _).le).trans ?_
  rw [show 24*bitsFor k = 16*bitsFor k+8*bitsFor k by omega,
    rho_add,← mul_assoc,rho_cancel,one_mul]
  exact (rho_antitone (by have := (rain_size kp).1; omega : 5 ≤ 8*bitsFor k)).trans_eq
    (by norm_num [rho])

include p kp in
theorem Window.trimmed_gap (h : Mixed query t M s m c) (a : tells M f)
    (l : t ≤ k) (q : s ≤ 2^k) (u : m ≤ k^16) (b : lowPower x k c) :
    prob (fun i => f (y i)) - prob (fun i => f (x i)) ≤ 1/6 := by
  obtain ⟨M',w,c',P,z,t',e,j⟩ := p.trim kp l h q b
  obtain ⟨g,t,d,m⟩ := a
  obtain ⟨G,r,v,s⟩ := j _ t
  let F (x) := d ≤ G x
  have d0 := p.restricted_gap kp z (f:=F) ⟨_,r,d,fun _ => Iff.rfl⟩ l q (b.pays t')
  have e0 : prob (fun i => f (y i)) ≤ prob P + prob (fun i => F (y i)) :=
    prob_bound fun j h v => ((m _).mp v).trans (s j h)
  have e1 : prob (fun i => F (x i)) ≤ prob (fun i => f (x i)) :=
    prob_mono' fun j h => (m _).mpr (le_trans h (v _))
  linarith only [d0,e0,e1,e.trans (pruned_cost kp u)]

include p kp in
theorem Window.gap_price (h : Mixed query t M s m c) (a : tells M f)
    (l : t ≤ k) (q : s ≤ 2^k) (u : m ≤ k^16) :
    rho 8300*(k:ℝ)^2*(prob (fun i => f (y i))-prob (fun i => f (x i))-1/6) ≤
    gain x c := by
  have z : 0 ≤ rho 8300*(k:ℝ)^2 := mul_nonneg (rho_pos _).le (sq_nonneg _)
  by_cases b : lowPower x k c
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos z
      (sub_nonpos.mpr (p.trimmed_gap kp h a l q u b))) (gain_nonneg h.rising.1)
  refine le_trans (mul_le_of_le_one_right z ?_) (le_of_not_ge b)
  have v : prob (fun j => f (y j)) ≤ 1 := avg_upper fun _ => flag_le _
  have w : 0 ≤ prob (fun j => f (x j)) := avg_nn fun _ => flag_nn _
  linarith only [v,w]

end

end MonotoneClique

#print axioms MonotoneClique.Mixed.rising
#print axioms MonotoneClique.gain_nonneg
#print axioms MonotoneClique.gain_add
#print axioms MonotoneClique.hot_paid
#print axioms MonotoneClique.extendBits_mono
#print axioms MonotoneClique.clip_le
#print axioms MonotoneClique.clip_ge
#print axioms MonotoneClique.lowPower.pays
#print axioms MonotoneClique.Window.missed
#print axioms MonotoneClique.Window.trim
#print axioms MonotoneClique.pruned_cost
#print axioms MonotoneClique.Window.trimmed_gap
#print axioms MonotoneClique.Window.gap_price
