import Enhanced
import Control

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Ranked Graph -/

section
variable {a d b g n j k s m w r K l t h Q L : ℕ}

def branchBound (a s r m d : ℕ) :=
  2^111*(mixedFactor*(2^d*(2^(4*a+1)*((scaleCap a (max (Nat.log 2 s + 1) r))^2+m))))

theorem branch_cap (a s r m d : ℕ) : m ≤ branchBound a s r m d := by
  have p : 0 < mixedFactor := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  unfold branchBound
  refine le_trans (Nat.le_add_left m ((scaleCap a (max (Nat.log 2 s + 1) r))^2)) ?_
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(4*a+1)))
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans
    ((Nat.le_mul_of_pos_left _ p).trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem rank_graph (ha : 32 ≤ a) (large : (3*a-8)*2^(4*a)+38 ≤ Nat.log 2 n)
    (z : RankedCoins entry (Clique (Fin n) 2 (n/2)) s r m d) :
    n^(2*(a-8)) ≤ 2^((2*(a-8))*(38+(3*a-8))+16*(3*a-8)) * (max (Nat.log 2 s) r)^(3*a-8) ∨
    n^2 ≤ branchBound a s r m d := by
  let L := Nat.log 2 n
  let w := 3*a-8
  let b := (L-38)/w
  let j := (a-8)*b-8
  let h := a*(2*b)
  have wp : 0 < w := by unfold w;omega
  have lp : w*2^(4*a)+38 ≤ L := large
  have bp : 2^(4*a) ≤ b :=
    (Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm];omega)
  have t : w*b+38 ≤ L := by
    have e : w*b ≤ L-38 := Nat.mul_div_le _ _
    omega
  have u : L+1 ≤ w*b+38+w := by
    have e := Nat.mod_lt (L-38) wp
    have f := Nat.mod_add_div (L-38) w
    unfold b
    omega
  have v : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨D,J,A,B,E,Q,P⟩ := grid_weights (b:=b) (w:=w) (j:=j) (h:=h) ha bp rfl rfl rfl
  by_cases sb : max (Nat.log 2 s) r < 2^(2*j)
  · right
    by_cases m0 : n^2 ≤ m
    · exact m0.trans (branch_cap _ _ _ _ _)
    have nn : n ≠ 0 := by rintro rfl; simp at large
    have i : m ≤ 2^(2*(L+1)) := by
      rw [mul_comm,pow_mul]
      exact (le_of_not_ge m0).trans (Nat.pow_le_pow_left v.le _)
    let T := max (Nat.log 2 s + 1) r
    have u0 : T ≤ stepSize a b := by change _ ≤ 2^(2*j);unfold T;omega
    have i0 : m ≤ (stepSize a b)^16 := by
      change _ ≤ (2^(2*j))^16
      rw [← pow_mul];exact i.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨i,g,q,r1,j1,z1⟩ := pick_scale bp u0 i0
    let j' := (a-8)*i-8
    let h' := a*(2*i)
    obtain ⟨D',J',A',B',E',_,_⟩ := grid_weights (b:=i) (w:=w) (j:=j') (h:=h') ha g rfl rfl rfl
    have l : w*i ≤ w*b := Nat.mul_le_mul_left _ q
    have y : 2^(h'+j'+46) ≤ n :=
      (Nat.pow_le_pow_right (by decide) (show h'+j'+46 ≤ L by omega)).trans (Nat.pow_log_le_self _ nn)
    change T ≤ 2^(2*j') at r1
    unfold T at r1
    have a1 : s ≤ 2^(2^(2*j')) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have t0 := rank_grid D' (h:=h') rfl J' A' (by omega) y z a1 (by omega) j1
    exact t0.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z1)))
  exact .inl (combined_trade v u P (le_of_not_gt sb))

theorem adaptive_graph (ha : 32 ≤ a) (large : (3*a-8)*2^(4*a)+38 ≤ Nat.log 2 n)
    (e : 2 ≤ r) (z : AdaptiveCoins entry (Clique (Fin n) 2 (n/2)) s r m d) :
    n^(2*(a-8)) ≤ 2^((2*(a-8))*(38+(3*a-8))+16*(3*a-8)) * (max (Nat.log 2 (s+d)) r)^(3*a-8) ∨
    n^2 ≤ branchBound a (s+d) r m d :=
  rank_graph ha large (z.ranked e)

end

/-! ### Inversion -/

section
variable {X Y I J E : Type} {v : I → Bit X} {A B : Set (X → ℝ)}
    {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} {s m t k d : ℕ}
    {f : Bit X} {c : X → ℝ}
variable {P L H : Bit X} {b n w : ℕ} {D : Set (X → ℝ)} {a r : ℕ}

/-- A straight-line circuit. Each inverter forms the complement of a threshold
comparison. The bounds s and m count non-inverters and special wires,
respectively, and d counts inverters. -/
inductive Inverters {X : Type} (t : ℕ) :
    Set (X → ℝ) → Bit X → ℕ → ℕ → ℕ → Prop where
  | output {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} :
      tells A f → Inverters t A f s m d
  | real {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} {E : Type} [Fintype E]
      {g : E → X → ℝ} {h : (E → ℝ) → ℝ} :
      Fintype.card E ≤ t → (∀ i, g i ∈ A) → Monotone h →
      Inverters t (insert (fun x => h (fun i => g i x)) A) f s m d →
      Inverters t A f (s+1) m d
  | special {A : Set (X → ℝ)} {f : Bit X} {s m d : ℕ} {E : Type} [Fintype E]
      {g : E → X → ℝ} {q : E → ℝ} {h : Bit (Bit E)} :
      (∀ i, g i ∈ A) → Monotone h →
      Inverters t (insert (booleanGate g q h) A) f s m d →
      Inverters t A f (s+1) (m+Fintype.card E) d
  | invert {A : Set (X → ℝ)} {p f : Bit X} {s m d : ℕ} :
      tells A p → Inverters t (insert (fun x => flag (¬ p x)) A) f s m d →
      Inverters t A f s m (d+1)

def matchesOn (R : Bit X) (A B : Set (X → ℝ)) :=
  ∀ u ∈ A, ∃ g ∈ B, ∀ x, R x → u x = g x

theorem matchesOn.extend {R : Bit X} {u w : X → ℝ}
    (e : matchesOn R A B) (p : ∀ x, R x → u x = w x) :
    matchesOn R (insert u A) (insert w B) := by
  rintro f (rfl|h)
  · exact ⟨_,.inl rfl,p⟩
  obtain ⟨g,t,q⟩ := e _ h
  exact ⟨_,.inr t,q⟩

theorem matchesOn.read {R : Bit X} (e : matchesOn R A B) (u : tells A f) :
    ∃ F, tells B F ∧ ∀ x, R x → (f x ↔ F x) := by
  obtain ⟨v,g,q,h⟩ := u
  obtain ⟨w,p,b⟩ := e _ g
  exact ⟨fun x => q ≤ w x,⟨w,p,q,fun _ => Iff.rfl⟩,fun x t => by rw [h,b x t]⟩

theorem Inverters.freeze {R : Bit X} (a : Inverters t A f s m d)
    (u : ∀ b : ℝ, (fun _ => b) ∈ B) (e : matchesOn R A B) :
    ∃ F, Program t B F s m d ∧ ∀ x, R x → (f x ↔ F x) := by
  induction a generalizing R B with
  | output h =>
    obtain ⟨F,p,q⟩ := e.read h
    exact ⟨F,.output p,q⟩
  | @real A f s m d E _ g h l q z _ ih =>
    choose w p b using fun i => e _ (q i)
    let v := fun x => h (fun i => w i x)
    obtain ⟨F,g',j⟩ := ih (B:=insert v B) (fun a => .inr (u a))
      (e.extend (fun x r => congrArg h (funext fun i => b i x r)))
    exact ⟨F,.real l p z g',j⟩
  | @special A f s m d E _ g q h l z _ ih =>
    choose w p b using fun i => e _ (l i)
    have a : ∀ x, R x → booleanGate g q h x = booleanGate w q h x := by
      intro x r
      unfold booleanGate compareAt
      simp only [fun i => b i x r]
    obtain ⟨F,g',j⟩ := ih (B:=insert (booleanGate w q h) B)
      (fun a => .inr (u a)) (e.extend a)
    exact ⟨F,.special (q:=q) p z g',j⟩
  | @invert A p f s m d j _ ih =>
    obtain ⟨P,a,b⟩ := e.read j
    have lo : matchesOn (fun x => R x ∧ ¬ P x) (insert (fun x => flag (¬ p x)) A) B := by
      rintro g (rfl|h)
      · exact ⟨_,u 1,fun x r => flag_yes (mt (b x r.1).mp r.2)⟩
      obtain ⟨w,v,q⟩ := e _ h
      exact ⟨_,v,fun x r => q x r.1⟩
    have hi : matchesOn (fun x => R x ∧ P x) (insert (fun x => flag (¬ p x)) A) B := by
      rintro g (rfl|h)
      · exact ⟨_,u 0,fun x r => flag_no (not_not.mpr ((b x r.1).mpr r.2))⟩
      obtain ⟨w,v,q⟩ := e _ h
      exact ⟨_,v,fun x r => q x r.1⟩
    obtain ⟨G,v,r⟩ := ih u lo
    obtain ⟨H,w,q⟩ := ih u hi
    refine ⟨_,.branch a v w,fun x hx => ?_⟩
    by_cases i : P x
    · rw [if_pos i];exact q x ⟨hx,i⟩
    rw [if_neg i];exact r x ⟨hx,i⟩

theorem Inverters.adaptive (z : Inverters t (inputsReal v) f s m d) :
    Adaptive v f s t m d := by
  obtain ⟨F,a,b⟩ := z.freeze (R:=fun _ => True) (B:=inputsReal v)
    (fun _ => .inr ⟨_,rfl⟩) (fun g j => ⟨g,j,fun _ _ => rfl⟩)
  have u : f = F := funext fun x => propext (b x trivial)
  exact u.symm ▸ (show Adaptive v F s t m d from a)

def InverterCoins (v : I → Bit X) (f : Bit X) (s t m d : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (c : Coin K) (b : K → Bit X),
    (∀ k, Inverters t (inputsReal v) (b k) s m d) ∧ Good c b f

theorem InverterCoins.adaptive (z : InverterCoins v f s t m d) : AdaptiveCoins v f s t m d := by
  obtain ⟨K,i,c,b,h,g⟩ := z
  exact ⟨K,i,c,b,fun k => (h k).adaptive,g⟩

theorem inverter_graph (ha : 32 ≤ a) (large : (3*a-8)*2^(4*a)+38 ≤ Nat.log 2 n)
    (e : 2 ≤ r) (z : InverterCoins entry (Clique (Fin n) 2 (n/2)) s r m d) :
    n^(2*(a-8)) ≤ 2^((2*(a-8))*(38+(3*a-8))+16*(3*a-8)) * (max (Nat.log 2 (s+d)) r)^(3*a-8) ∨
    n^2 ≤ branchBound a (s+d) r m d :=
  adaptive_graph ha large e z.adaptive

end

end MonotoneClique

#print axioms MonotoneClique.branch_cap
#print axioms MonotoneClique.rank_graph
#print axioms MonotoneClique.adaptive_graph
#print axioms MonotoneClique.matchesOn.extend
#print axioms MonotoneClique.matchesOn.read
#print axioms MonotoneClique.Inverters.freeze
#print axioms MonotoneClique.Inverters.adaptive
#print axioms MonotoneClique.InverterCoins.adaptive
#print axioms MonotoneClique.inverter_graph
