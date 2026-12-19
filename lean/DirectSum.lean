import WireCost
import MixedModel
import Encoding

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Copies -/

section
variable {V X Y I : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k w s m r : ℕ}
    {U T S : Finset V} {F G : Family V} {B J : Finset Y} {N : Bit X}
    {A : Pool (Bit V)} {f g : Bit (Bit V)} {c d : Bit V → ℝ}
def copies (I : Type) (f : Bit (Bit V)) : Bit (Bit (I × V)) :=
  fun z => ∃ i : I, f (fun v => z (i,v))

def changeAt (a : Bit (I × V)) (i : I) (z : Bit V) : Bit (I × V) :=
  fun p => if p.1 = i then z p.2 else a p

omit [Fintype V] in
theorem change_wire (a : Bit (I × V)) (i : I) (g : Bit (Bit (I × V)))
    (u : g ∈ source query) : g ∘ changeAt a i ∈ source query := by
  rcases u with ⟨⟨j,v⟩,rfl⟩|u
  · by_cases t : j = i
    · exact .inl ⟨v,by ext; simp [query,changeAt,t]⟩
    by_cases h : a (j,v)
    · exact .inr (.inl (by ext; simp [changeAt,query,t,h]))
    exact .inr (.inr (by ext; simp [changeAt,query,t,h]))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with rfl|rfl
  · exact source.true_mem _
  exact source.false_mem _

end

/-! ### Block Gain -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}
variable {K : Type} [Fintype K] {a : Coin K} {b : K → Bit (Bit V)} {D' : K → Bit V → ℝ}

theorem Coin.mul (a : Coin K) (r : ℝ) (f : K → ℝ) :
    a.mean (fun i => r*f i) = r*a.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def measured {X I : Type} (v : I → Bit X) (f : Bit X) (t s m : ℕ) (c : X → ℝ) :=
  ∃ A n w, Mixed v t A n w c ∧ n ≤ s ∧ w ≤ m ∧ tells A f

def coinPrice (k : ℕ) := rho 8300*(k:ℝ)^2/6

include p kp in
theorem Window.block_gain (h : ∀ i, measured query (b i) t s m (D' i))
    (l : t ≤ k) (q : s ≤ 2^k) (u : m ≤ k^16)
    (pos : ∀ j, 2/3 ≤ a.mean (fun i => flag (b i (y j))))
    (neg : ∀ j, a.mean (fun i => flag (b i (x j))) ≤ 1/3) :
    ∃ r, coinPrice k ≤ a.mean (fun i => D' i (x r)) - a.mean (fun i => D' i ⊥) := by
  let z := rho 8300*(k:ℝ)^2
  have e (i) : z*(prob (fun j => b i (y j)) - prob (fun j => b i (x j)) - 1/6) ≤
      gain x (D' i) := by
    obtain ⟨_,_,_,h,n,w,d⟩ := h i
    exact p.gap_price kp h d l (n.trans q) (w.trans u)
  have g := a.le e
  unfold prob gain at g
  rw [a.mul,a.sub,a.sub,a.const,a.avg,a.avg,a.avg] at g
  have hp := avg_lower pos
  have hn := avg_upper neg
  let F (r : X) := a.mean (fun i => D' i (x r) - D' i ⊥)
  obtain ⟨i,_,v⟩ := exists_max_image univ F univ_nonempty
  have d : avg F ≤ F i := avg_upper (fun j => v j (mem_univ _))
  refine ⟨i,?_⟩
  rw [← a.sub]
  refine le_trans ?_ (g.trans d)
  change z / 6 ≤ _
  have t0 : 0 ≤ z := mul_nonneg (rho_pos _).le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hp t0,mul_le_mul_of_nonneg_left hn t0]

end

/-! ### Coin Chain -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

theorem measured.bounds {U I : Type} {v : I → Bit U} {f : Bit U} {c : U → ℝ}
    (h : measured v f t s m c) (z : U) : 0 ≤ c z ∧ c z ≤ m := by
  obtain ⟨_,_,_,w,_,q,_⟩ := h
  exact ⟨(w.bounded z).1,(w.bounded z).2.trans (Nat.cast_le.mpr q)⟩

theorem measured.substitute {U I J Z : Type} {v : I → Bit U} {w : J → Bit Z}
    {f : Bit U} {c : U → ℝ} (h : measured v f t s m c) (φ : Z → U)
    (z : ∀ i, v i ∘ φ ∈ source w) : measured w (f ∘ φ) t s m (c ∘ φ) := by
  obtain ⟨_,_,_,a,r,q,l⟩ := h
  obtain ⟨_,g,d⟩ := a.project l φ z
  exact ⟨_,_,_,g,r,q,d⟩

include p kp in
theorem Window.random_chain {K : Type} [Fintype K] {μ : Coin K}
    {v : K → Bit (Bit (I × V))} {c : K → Bit (I × V) → ℝ}
    (z : ∀ i, measured query (v i) t s m (c i)) (u : Good μ v (copies I f))
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) (J : Finset I) :
    ∃ a : Bit (I × V), (∀ i ∉ J, ∀ v, ¬a (i,v)) ∧ ¬copies I f a ∧
      J.card * coinPrice k ≤ μ.mean (fun i => c i a) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨⊥,by simp,?_,?_⟩
    · rintro ⟨i,h⟩
      exact empty h
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact (μ.const 0).symm.le.trans (μ.le fun i => ((z i).bounds ⊥).1)
  | @insert i J n ih =>
    obtain ⟨a,d,h,t⟩ := ih
    have eq : changeAt a i ⊥ = a := by
      ext ⟨j,v⟩
      by_cases e : j = i
      · subst j
        simp [changeAt,d _ n _]
      simp [changeAt,e]
    have yes (j) : copies I f (changeAt a i (y j)) := by
      refine ⟨i,?_⟩
      simpa [changeAt] using pos j
    have no (r) : ¬copies I f (changeAt a i (x r)) := by
      rintro ⟨j,e⟩
      by_cases l : j = i
      · subst j
        exact neg _ (by simpa [changeAt] using e)
      exact h ⟨j,by simpa [changeAt,l] using e⟩
    have h0 (j) := (z j).substitute (changeAt a i) (w:=query)
      (fun r => change_wire a i (query r) (.inl ⟨r,rfl⟩))
    obtain ⟨r,inc⟩ := p.block_gain kp h0 l sb mp (a:=μ)
      (fun j => (u _).1 (yes j)) (fun r => (u _).2 (no r))
    refine ⟨_,?_,no r,?_⟩
    · intro j hj v
      obtain ⟨e,q⟩ := not_or.mp (mt mem_insert.mpr hj)
      simp [changeAt,e,d j q v]
    simp only [Function.comp_apply,eq] at inc
    rw [card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    linarith only [inc,t]

end

/-! ### Coin Direct -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}

def mixedFactor : ℕ := 6*2^8300

theorem coin_price_eq (k : ℕ) : (mixedFactor:ℝ)*coinPrice k = (k:ℝ)^2 := by
  unfold mixedFactor coinPrice
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  rw [← mul_div_assoc,← mul_assoc, mul_assoc 6, rho_cancel]
  ring

include p kp in
theorem Window.random_direct [Fintype I] (z : MixedCoins query (copies I f) s t m)
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) : Fintype.card I * k^2 ≤ mixedFactor*m := by
  obtain ⟨K,_,μ,v,a,b⟩ := z
  have h (i) : ∃ c, measured query (v i) t s m c := by
    obtain ⟨_,_,_,_,h,u,w,d⟩ := a i
    exact ⟨_,_,_,_,h,u,w,d⟩
  choose c e using h
  obtain ⟨w,_,_,d⟩ := p.random_chain kp e b pos neg empty sb l mp univ
  rw [card_univ] at d
  have r := mul_le_mul_of_nonneg_left
    (d.trans ((μ.le (fun i => ((e i).bounds w).2)).trans_eq (μ.const _)))
    (Nat.cast_nonneg (α:=ℝ) mixedFactor)
  rw [mul_left_comm,coin_price_eq] at r
  exact_mod_cast r

include p kp in
theorem Window.random_via {L J : Type} {v : J → Bit L} {g : Bit L} [Fintype I]
    (a : Projects query (copies I f) v g) (z : MixedCoins v g s t m)
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) : Fintype.card I * k^2 ≤ mixedFactor*m := by
  obtain ⟨φ,e,h⟩ := a
  have q := z.project φ h
  rw [e] at q
  exact p.random_direct kp q pos neg empty sb l mp

end

/-! ### Ranked Model -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}

def extendsInput (v : I → Bit X) (a b : X) := ∀ i, v i a → v i b

def rankCut (r : X → ℕ) (f : Bit X) (i : ℕ) (a : X) :=
  i < r a ∨ i = r a ∧ f a

def Ranked (v : I → Bit X) (f : Bit X) (s t m d : ℕ) :=
  ∃ r : X → ℕ, (∀ x, r x < 2^d) ∧ (∀ a b, extendsInput v a b → r a ≤ r b) ∧
    ∀ i, i < 2^d → MixedCircuit v (rankCut r f i) s t m

def RankedCoins (v : I → Bit X) (f : Bit X) (s t m d : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (b : K → Bit X),
    (∀ k, Ranked v (b k) s t m d) ∧ Good c b f

theorem MixedCircuit.ranked (a : MixedCircuit v f s t m) : Ranked v f s t m 0 := by
  refine ⟨fun _ => 0,by simp,fun _ _ _ => le_rfl,?_⟩
  intro i l
  have : i = 0 := by simpa using l
  have e : rankCut (fun _ => 0) f i = f := by ext; simp [rankCut,this]
  rwa [e]

theorem MixedCoins.ranked (a : MixedCoins v f s t m) : RankedCoins v f s t m 0 := by
  obtain ⟨K,o,c,b,u,w⟩ := a
  exact ⟨K,o,c,b,fun k => (u k).ranked,w⟩

theorem extendsInput.map {w : J → Bit Y} {φ : Y → X}
    (z : ∀ i, v i ∘ φ ∈ source w) {a b : Y} (h : extendsInput w a b) :
    extendsInput v (φ a) (φ b) := by
  intro i
  change (v i ∘ φ) a → (v i ∘ φ) b
  rcases z i with ⟨j,t⟩|u
  · rw [← t];exact h j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with l|l <;> rw [l] <;> exact id

theorem RankedCoins.project {w : J → Bit Y} (a : RankedCoins v f s t m d)
    (φ : Y → X) (z : ∀ i, v i ∘ φ ∈ source w) : RankedCoins w (f ∘ φ) s t m d := by
  obtain ⟨K,o,c,b,u,w⟩ := a
  refine ⟨K,o,c,fun i => b i ∘ φ,?_,fun i => w (φ i)⟩
  intro i
  obtain ⟨r,n,h,g⟩ := u i
  exact ⟨r ∘ φ,fun _ => n _,fun _ _ a => h _ _ (a.map z),fun _ t => (g _ t).project φ z⟩

end

/-! ### Ranked Fund -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}

def unitPrice (k : ℕ) := rho 8300*(k:ℝ)^2

theorem price_nn (k : ℕ) : 0 ≤ unitPrice k := mul_nonneg (rho_pos _).le (sq_nonneg _)

def fund (k m d : ℕ) := (2:ℝ)^d*(unitPrice k+m)

def Funded (v : I → Bit X) (f : Bit X) (s t m k d : ℕ) (C : X → ℝ) :=
  (∀ a, 0 ≤ C a ∧ C a ≤ fund k m d) ∧ ∀ a, ∃ g c, measured v g t s m c ∧
    ∀ z, extendsInput v a z → (f z → g z) ∧
      unitPrice k*(flag (g z)-flag (f z)) + (c z - c a) ≤ C z - C a

theorem Ranked.funded (a : Ranked v f s t m d) (k : ℕ) : ∃ C, Funded v f s t m k d C := by
  obtain ⟨r,l,u,o⟩ := a
  have q (i) : ∃ c, (i : ℕ) < 2^d → measured v (rankCut r f i) t s m c := by
    by_cases h : i < 2^d
    · obtain ⟨A,n,w,c,h',e,r,z⟩ := o _ h
      exact ⟨c,fun _ => ⟨_,_,_,h',e,r,z⟩⟩
    exact ⟨fun _ => 0,fun p => (h p).elim⟩
  choose D w using q
  let y := unitPrice k + m
  have p : 0 ≤ unitPrice k := price_nn _
  have n : 0 ≤ y := add_nonneg p (Nat.cast_nonneg _)
  have b (i z) := (w _ (l i)).bounds z
  let C (x) := (r x:ℝ)*y + D (r x) x
  refine ⟨C,fun x => ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) n) (b x x).1,?_⟩,?_⟩
  · have t : (r x:ℝ)+1 ≤ 2^d := by exact_mod_cast l x
    have e := mul_le_mul_of_nonneg_right t n
    change _ ≤ _*y
    unfold C
    have j : (m:ℝ) ≤ y := le_add_of_nonneg_left p
    linarith only [e,(b x x).2,j]
  intro x
  refine ⟨_,_,w _ (l x),?_⟩
  intro z h
  rcases (u x z h).eq_or_lt with e|e
  · have j : rankCut r f (r x) z ↔ f z := by simp [rankCut,e]
    refine ⟨j.mpr,?_⟩
    rw [propext j,sub_self,mul_zero]
    unfold C
    rw [e]
    linarith
  refine ⟨fun _ => Or.inl e,?_⟩
  have j : (r x:ℝ)+1 ≤ r z := by exact_mod_cast e
  have v : unitPrice k*(flag (rankCut r f (r x) z)-flag (f z)) ≤ unitPrice k :=
    mul_le_of_le_one_right p ((sub_le_self _ (flag_nn _)).trans (flag_le _))
  have o := mul_le_mul_of_nonneg_right j n
  unfold C
  have z1 : unitPrice k+m = y := rfl
  linarith only [o,v,(b x z).2,(b z z).1,z1]

theorem Funded.project {w : J → Bit Y} {C : X → ℝ} (a : Funded v f s t m k d C)
    (φ : Y → X) (z : ∀ i, v i ∘ φ ∈ source w) : Funded w (f ∘ φ) s t m k d (C ∘ φ) := by
  refine ⟨fun _ => a.1 _,fun y => ?_⟩
  obtain ⟨_,_,h,t⟩ := a.2 (φ y)
  exact ⟨_,_,h.substitute φ z,fun _ l => t _ (l.map z)⟩

end

/-! ### Funded Gap -/

section
variable {V X Y I E : Type} [Fintype V] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x : X → Bit V} {y : Y → Bit V} {k d r s m n w : ℕ}
    {A B J : Finset Y} {U T S : Finset V} {W : Y → Finset V}
    {D : Finset (Family V)} {F : Family V}
variable (p : Window x y k) (kp : 2^256 ≤ k)
variable {H : Y → Finset (Family V)}
variable {f : Bit (Bit V)} {R : Bit (Bit V)} {t : ℕ} {M : Set (Bit V → ℝ)}
    {c : Bit V → ℝ} {P : Bit Y} {N : Bit X}
variable {K : Type} [Fintype K] {a : Coin K} {b : K → Bit (Bit V)} {D' : K → Bit V → ℝ}

include p kp in
theorem Window.funded_gap (h : Funded query f s t m k d c)
    (l : t ≤ k) (q : s ≤ 2^k) (u : m ≤ k^16) :
    rho 8300*(k:ℝ)^2*(prob (fun i => f (y i))-prob (fun i => f (x i))-1/6) ≤
    gain x c := by
  obtain ⟨g,C,⟨M,_,_,h',b,e,o⟩,v⟩ := h.2 ⊥
  have z := p.gap_price kp h' o l (b.trans q) (e.trans u)
  have r : prob (fun i => f (y i)) ≤ prob (fun i => g (y i)) :=
    prob_mono' fun _ a => (v _ (fun _ u => False.elim u)).1 a
  have e := avg_mono (fun i => (v (x i) (fun _ u => False.elim u)).2)
  rw [avg_add,avg_mul,avg_sub] at e
  unfold gain prob at *
  unfold unitPrice at e
  linarith only [e,z,mul_le_mul_of_nonneg_left r
    (mul_nonneg (rho_pos 8300).le (sq_nonneg (k:ℝ)))]

include p kp in
theorem Window.funded_block (h : ∀ i, Funded query (b i) s t m k d (D' i))
    (l : t ≤ k) (q : s ≤ 2^k) (u : m ≤ k^16)
    (pos : ∀ j, 2/3 ≤ a.mean (fun i => flag (b i (y j))))
    (neg : ∀ j, a.mean (fun i => flag (b i (x j))) ≤ 1/3) :
    ∃ r, coinPrice k ≤ a.mean (fun i => D' i (x r)) - a.mean (fun i => D' i ⊥) := by
  let z := rho 8300*(k:ℝ)^2
  have e (i) : z*(prob (fun j => b i (y j)) - prob (fun j => b i (x j)) - 1/6) ≤
      gain x (D' i) := by
    exact p.funded_gap kp (h i) l q u
  have g := a.le e
  unfold prob gain at g
  rw [a.mul,a.sub,a.sub,a.const,a.avg,a.avg,a.avg] at g
  have hp := avg_lower pos
  have hn := avg_upper neg
  let F (r : X) := a.mean (fun i => D' i (x r) - D' i ⊥)
  obtain ⟨i,_,v⟩ := exists_max_image univ F univ_nonempty
  have d : avg F ≤ F i := avg_upper (fun j => v j (mem_univ _))
  refine ⟨i,?_⟩
  rw [← a.sub]
  refine le_trans ?_ (g.trans d)
  change z / 6 ≤ _
  have t0 : 0 ≤ z := mul_nonneg (rho_pos _).le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hp t0,mul_le_mul_of_nonneg_left hn t0]

end

/-! ### Funded Chain -/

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
theorem Window.funded_chain {K : Type} [Fintype K] {μ : Coin K}
    {v : K → Bit (Bit (I × V))} {c : K → Bit (I × V) → ℝ}
    (z : ∀ i, Funded query (v i) s t m k d (c i)) (u : Good μ v (copies I f))
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) (J : Finset I) :
    ∃ a : Bit (I × V), (∀ i ∉ J, ∀ v, ¬a (i,v)) ∧ ¬copies I f a ∧
      J.card * coinPrice k ≤ μ.mean (fun i => c i a) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨⊥,by simp,?_,?_⟩
    · rintro ⟨i,h⟩
      exact empty h
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact (μ.const 0).symm.le.trans (μ.le fun i => ((z i).1 ⊥).1)
  | @insert i J n ih =>
    obtain ⟨a,d,h,t⟩ := ih
    have eq : changeAt a i ⊥ = a := by
      ext ⟨j,v⟩
      by_cases e : j = i
      · subst j
        simp [changeAt,d _ n _]
      simp [changeAt,e]
    have yes (j) : copies I f (changeAt a i (y j)) := by
      refine ⟨i,?_⟩
      simpa [changeAt] using pos j
    have no (r) : ¬copies I f (changeAt a i (x r)) := by
      rintro ⟨j,e⟩
      by_cases l : j = i
      · subst j
        exact neg _ (by simpa [changeAt] using e)
      exact h ⟨j,by simpa [changeAt,l] using e⟩
    have h0 (j) := (z j).project (changeAt a i) (w:=query)
      (fun r => change_wire a i (query r) (.inl ⟨r,rfl⟩))
    obtain ⟨r,inc⟩ := p.funded_block kp h0 l sb mp (a:=μ)
      (fun j => (u _).1 (yes j)) (fun r => (u _).2 (no r))
    refine ⟨_,?_,no r,?_⟩
    · intro j hj v
      obtain ⟨e,q⟩ := not_or.mp (mt mem_insert.mpr hj)
      simp [changeAt,e,d j q v]
    simp only [Function.comp_apply,eq] at inc
    rw [card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    linarith only [inc,t]

include p kp in
theorem Window.funded_direct [Fintype I] (z : RankedCoins query (copies I f) s t m d)
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) : Fintype.card I * k^2 ≤ mixedFactor*(2^d*(k^2+m)) := by
  obtain ⟨K,_,μ,v,a,b⟩ := z
  choose c e using fun i => (a i).funded k
  obtain ⟨w,_,_,dl⟩ := p.funded_chain kp e b pos neg empty sb l mp univ
  rw [card_univ] at dl
  have r := mul_le_mul_of_nonneg_left
    (dl.trans ((μ.le (fun i => ((e i).1 w).2)).trans_eq (μ.const _)))
    (Nat.cast_nonneg (α:=ℝ) mixedFactor)
  rw [mul_left_comm,coin_price_eq] at r
  have t : fund k m d ≤ 2^d*((k:ℝ)^2+m) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (sq_nonneg _) ((rho_antitone (Nat.zero_le 8300)).trans_eq (by simp [rho])))
      le_rfl) (by positivity)
  exact_mod_cast r.trans (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))

include p kp in
theorem Window.funded_via {L J : Type} {v : J → Bit L} {g : Bit L} [Fintype I]
    (a : Projects query (copies I f) v g) (z : RankedCoins v g s t m d)
    (pos : ∀ j, f (y j)) (neg : ∀ i, ¬f (x i)) (empty : ¬f ⊥)
    (sb : s ≤ 2^k) (l : t ≤ k) (mp : m ≤ k^16) : Fintype.card I * k^2 ≤ mixedFactor*(2^d*(k^2+m)) := by
  obtain ⟨φ,e,h⟩ := a
  have q := z.project φ h
  rw [e] at q
  exact p.funded_direct kp q pos neg empty sb l mp

end

end MonotoneClique

#print axioms MonotoneClique.change_wire
#print axioms MonotoneClique.Coin.mul
#print axioms MonotoneClique.Window.block_gain
#print axioms MonotoneClique.measured.bounds
#print axioms MonotoneClique.measured.substitute
#print axioms MonotoneClique.Window.random_chain
#print axioms MonotoneClique.coin_price_eq
#print axioms MonotoneClique.Window.random_direct
#print axioms MonotoneClique.Window.random_via
#print axioms MonotoneClique.MixedCircuit.ranked
#print axioms MonotoneClique.MixedCoins.ranked
#print axioms MonotoneClique.extendsInput.map
#print axioms MonotoneClique.RankedCoins.project
#print axioms MonotoneClique.price_nn
#print axioms MonotoneClique.Ranked.funded
#print axioms MonotoneClique.Funded.project
#print axioms MonotoneClique.Window.funded_gap
#print axioms MonotoneClique.Window.funded_block
#print axioms MonotoneClique.Window.funded_chain
#print axioms MonotoneClique.Window.funded_direct
#print axioms MonotoneClique.Window.funded_via
