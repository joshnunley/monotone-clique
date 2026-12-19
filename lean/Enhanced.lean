import Verifier
import Matchings
import Packing

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Shared Price -/

section
variable {a d b g n j k s m w r K l t h : ℕ}

theorem shared_price (ht : t ≤ 2^h) (hw : w ≤ 2^h) (u : h+4 ≤ 4*l) :
    tableCost h l t w ≤ 2^16*2^h*(4*l)^6 := by
  let x := 2^h
  let p := 4*l
  unfold tableCost deskSize verifyBits quickCheck quickRaw treeCost fftCost gateCost
  rw [pow_add 2 h 3]
  calc
    _ ≤ 2+(2*x+(x+2*x*p)) +
        ((x*128*p^3 + 2*(x*2^3*32*p^2)) * (p*(4+p^2*5)) +
          ((2*x+x)*(p*6+1)+1)) := by
          dsimp only [p,x]
          gcongr; omega
    _ ≤ 2^16*x*p^6 := by
      have X : 0 < x := by unfold x; positivity
      have r (i : ℕ) (e : i ≤ 6) : x*p^i ≤ x*p^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < p from by unfold p; omega) e)
      linarith only [X,r 0 (by decide),r 1 (by decide),r 3 (by decide),r 4 (by decide),
        r 5 (by decide),Nat.zero_le (x*p^6)]

theorem price_small (ht : t ≤ 2^h) (hw : w ≤ 2^h) (u : h+4 ≤ 4*l) (hl : 132 ≤ l) :
    tableCost h l t w ≤ 2^h*2^l := by
  have p : (4*l)^6 ≤ 8^6*(33^6*2^(l/2)) := by
    calc
      _ ≤ (8*(l/2+33))^6 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ (absorb_log _)
  calc
    _ ≤ _ := shared_price ht hw u
    _ ≤ 2^16*2^h*(8^6*(33^6*2^(l/2))) := Nat.mul_le_mul_left _ p
    _ = 2^h*((2^16*8^6*33^6)*2^(l/2)) := by ring
    _ ≤ 2^h*(2^65*2^(l/2)) := by gcongr; decide
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end

/-! ### Shared Room -/

section
variable {a d b g n j k s m w r K l t h : ℕ}

theorem shared_room (e : 0 < g) (u : 2*b ≤ 2^h*2^l)
    (c : tableCost h l t w ≤ 2^h*2^l) (z : 16*2^h*g*2^l ≤ n) :
    tableCost h l t w ≤ n/2 ∧ sharedCost h l t w b g + n/2 ≤ n := by
  let v := 2^h*2^l*g
  have y : 2^h*2^l ≤ v := Nat.le_mul_of_pos_right _ e
  have s : 16*v ≤ n := by rw [show 16*v=16*2^h*g*2^l by unfold v;ring];exact z
  have a : 2*(b*g) ≤ v := by rw [← mul_assoc];exact Nat.mul_le_mul_right g u
  have r : sharedCost h l t w b g ≤ 2*(b*g) + 2*v + 2^h*2^l + 4*tableCost h l t w := by
    unfold sharedCost cardSize tableCost deskSize v
    simp only [mul_add,mul_one]
    linarith only [Nat.zero_le (2^h),Nat.zero_le (verifyBits l t)]
  omega

theorem choose_groups (d a : ℕ) (v : 0 < d) (z : 0 < a)
    (lo : 16*d*a ≤ n) :
    ∃ g, 0 < g ∧ 16*d*g*a ≤ n ∧ n ≤ 32*d*g*a := by
  let t := 16*d*a
  let g := n/t
  have r : 0 < t := by unfold t; positivity
  have p : 0 < g := Nat.div_pos lo r
  have f : t*g ≤ n := Nat.mul_div_le _ _
  have q : t ≤ t*g := Nat.le_mul_of_pos_right _ p
  have v' : n < t*g+t := by
    have := Nat.mod_add_div n t
    have := Nat.mod_lt n r
    unfold g
    omega
  refine ⟨g,p,?_,?_⟩
  · rw [show 16*d*g*a=t*g by unfold t;ring]
    exact f
  rw [show 32*d*g*a=2*(t*g) by unfold t;ring]
  omega

theorem anchor_fits (e : b*2^t ≤ (2^h)^2)
    (u : h+1 ≤ l+t) : 2*b ≤ 2^h*2^l := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^t by positivity)
  calc
    _ = 2*(b*2^t) := by ring
    _ ≤ 2*(2^h)^2 := Nat.mul_le_mul_left _ e
    _ = 2^h*2^(h+1) := by rw [pow_succ];ring
    _ ≤ 2^h*2^(l+t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)
    _ = _ := by rw [pow_add,mul_assoc]

theorem grid_wire_price (u : d^2 ≤ 4*b*(2^14*2^(2*j+1)))
    (f : n ≤ 32*d*g*2^(j+42))
    (t : b*g^2*(2^(2*j))^2 ≤ w*m) : n^2 ≤ 2^111*(w*m) := by
  have z := Nat.mul_le_mul_right (32^2*g^2*(2^(j+42))^2) u
  calc
    _ ≤ (32*d*g*2^(j+42))^2 := Nat.pow_le_pow_left f _
    _ = d^2*(32^2*g^2*(2^(j+42))^2) := by ring
    _ ≤ _ := z
    _ = 2^111*(b*g^2*(2^(2*j))^2) := by
      rw [pow_add 2 j 42,pow_succ 2 (2*j),mul_comm 2 j,pow_mul 2 j 2]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ t

end

/-! ### Grid Weights -/

section
variable {a d b g n j k s m w r K l t h : ℕ}

theorem grid_weights (ha : 32 ≤ a) (hb : 2^(4*a) ≤ b) (hw : w = 3*a-8)
    (hj : j = (a-8)*b-8) (hh : h = a*(2*b)) :
    2*(2^a)^4 ≤ 2*b ∧ 128 ≤ j ∧ 2*j+15+8*(2*b) ≤ h ∧ h+2*w ≤ 3*j+57 ∧
    h+j+46 = w*b+38 ∧ h+j+46+w ≤ 8*j ∧ (2*(a-8))*b = 2*j+16 := by
  have r : 4*a < b := (Nat.lt_two_pow_self).trans_le hb
  have c : 32*b ≤ a*b := Nat.mul_le_mul_right _ ha
  have e : h = 2*(a*b) := by rw [hh];ring
  rw [Nat.sub_mul] at hj
  have i : w*b = 3*(a*b) - 8*b := by rw [hw,Nat.sub_mul,mul_assoc]
  rw [← pow_mul,mul_comm a 4,mul_assoc 2 (a-8),Nat.sub_mul]
  omega

end

/-! ### Mixed Scale -/

section
variable {a d b g n j k s m w r K l t h : ℕ}

set_option maxHeartbeats 550000 in
theorem mixed_grid (D : 2*(2^a)^4 ≤ d) (H : h = a*d) (J : 128 ≤ j)
    (L : 2*j+15+8*d ≤ h) (U : h+1 ≤ 3*j+57)
    (lo : 2^(h+j+46) ≤ n)
    (z : MixedCoins entry (Clique (Fin n) 2 (n/2)) s r m)
    (sb : s ≤ 2^(2^(2*j))) (mb : r ≤ 2^(2*j)) (mp : m ≤ (2^(2*j))^16) :
    n^2 ≤ 2^111*(mixedFactor*m) := by
  let I := Fin (2^14*2^(2*j+1))
  have f : Fintype.card I = 2^14*2^(2*j+1) := Fintype.card_fin _
  have i : Nonempty I := Fintype.card_pos_iff.mp (by rw [f];positivity)
  obtain ⟨M,_,⟨b⟩,x,y⟩ := grid_batches (I:=I) D (by
    rw [f,show 256 = (2:ℕ)^8 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have e : Fintype.card (Grid (2^a) d) = 2^h := by
    unfold Grid
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,H]
  rw [e,f] at x y
  have : Nonempty M := Fintype.card_pos_iff.mp (by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero,zero_mul] at x
    exact (not_le_of_gt (by positivity)) x)
  have a1 : 16*2^h*2^(j+42) = 2^(h+j+46) := by
    rw [show 16 = (2:ℕ)^4 from rfl,← pow_add,← pow_add]
    congr 1
    omega
  obtain ⟨g,ng,p,q⟩ := choose_groups (2^h) (2^(j+42)) (n:=n) (by positivity)
    (by positivity) (by rw [a1];exact lo)
  have : Nonempty (Fin g) := ⟨⟨0,ng⟩⟩
  rw [← pow_add 2 14] at y
  have v := anchor_fits y (l:=j+42) (by omega)
  have t := price_small (t:=2^14*2^(2*j+1)) (w:=2^10*2^(2*j+1)) (h:=h) (l:=j+42)
    (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)) (by omega) (by omega)
  obtain ⟨cost,room⟩ := shared_room ng v t p
  apply grid_wire_price x q
  have u1 : 2 ≤ 2^(2*j) := (show 2 ≤ 2^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have w1 : 2*2^(2*j) = 2^(2*j+1) := by rw [pow_succ,mul_comm]
  have w2 : forceRate (2^(2*j)) * 2^24 ≤ 2^(2*(j+42)) := by
    unfold forceRate
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have wide : 2^256 ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have p' := mixed_shared (G:=Fin g) u1 wide w1 w2 (by omega) f b e (by omega) (by omega)
    (K:=n/2) (by rw [f];exact cost) (W:=Fin n)
    (by rw [f,Fintype.card_fin,Fintype.card_fin];exact room) z sb mb mp
  rwa [Fintype.card_fin] at p'

end

/-! ### Mixed Graph -/

section
variable {a d b g n j k s m w r K l t h : ℕ}

theorem combined_trade {p L : ℕ} (v : n < 2^(L+1)) (u : L+1 ≤ w*b+38+w)
    (o : p*b = 2*j+16) (g : 2^(2*j) ≤ s) :
    n^p ≤ 2^(p*(38+w)+16*w) * s^w := by
  have t : (L+1)*p ≤ p*(38+w)+16*w + 2*j*w := calc
    _ ≤ (w*b+38+w)*p := Nat.mul_le_mul_right _ u
    _ = p*(38+w)+(p*b)*w := by ring
    _ = _ := by rw [o];ring
  refine le_trans (Nat.pow_le_pow_left v.le p) ?_
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide) t).trans ?_
  rw [pow_add,pow_mul 2 (2*j)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)

/-- At every fixed exponent below two thirds, sufficiently few ordinary
gates force a constant fraction of all possible graph inputs in wires
entering arbitrary monotone Boolean gates, counted with multiplicity. -/
theorem mixed_graph (ha : 32 ≤ a) (large : (3*a-8)*2^(4*a)+38 ≤ Nat.log 2 n)
    (z : MixedCoins entry (Clique (Fin n) 2 (n/2)) s r m) :
    n^(2*(a-8)) ≤ 2^((2*(a-8))*(38+(3*a-8))+16*(3*a-8)) * (max (Nat.log 2 s) r)^(3*a-8) ∨
    n^2 ≤ 2^111 * (mixedFactor * m) := by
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
    · have p : 0 < mixedFactor := Nat.mul_pos (by decide) (pow_pos (by decide) _)
      exact m0.trans ((Nat.le_mul_of_pos_left _ p).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have nn : n ≠ 0 := by rintro rfl; simp at large
    have c : 2^(h+j+46) ≤ n :=
      (Nat.pow_le_pow_right (by decide) (show h+j+46 ≤ L by omega)).trans (Nat.pow_log_le_self _ nn)
    have i : m ≤ 2^(2*(L+1)) := by
      rw [mul_comm,pow_mul]
      exact (le_of_not_ge m0).trans (Nat.pow_le_pow_left v.le _)
    have a1 : s ≤ 2^(2^(2*j)) := by
      have q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
      exact q.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact mixed_grid D (h:=h) rfl J A (by omega) c z a1 (by omega) (by
      rw [← pow_mul];exact i.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact .inl (combined_trade v u P (le_of_not_gt sb))

end

/-! ### Ranked Scale -/

section
variable {a d b g n j k s m w r K l t h Q : ℕ}

set_option maxHeartbeats 550000 in
theorem rank_grid (D : 2*(2^a)^4 ≤ d) (H : h = a*d) (J : 128 ≤ j)
    (L : 2*j+15+8*d ≤ h) (U : h+1 ≤ 3*j+57)
    (lo : 2^(h+j+46) ≤ n)
    (z : RankedCoins entry (Clique (Fin n) 2 (n/2)) s r m Q)
    (sb : s ≤ 2^(2^(2*j))) (mb : r ≤ 2^(2*j)) (mp : m ≤ (2^(2*j))^16) :
    n^2 ≤ 2^111*(mixedFactor*(2^Q*((2^(2*j))^2+m))) := by
  let I := Fin (2^14*2^(2*j+1))
  have f : Fintype.card I = 2^14*2^(2*j+1) := Fintype.card_fin _
  have i : Nonempty I := Fintype.card_pos_iff.mp (by rw [f];positivity)
  obtain ⟨M,_,⟨b⟩,x,y⟩ := grid_batches (I:=I) D (by
    rw [f,show 256 = (2:ℕ)^8 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have e : Fintype.card (Grid (2^a) d) = 2^h := by
    unfold Grid
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,H]
  rw [e,f] at x y
  have : Nonempty M := Fintype.card_pos_iff.mp (by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero,zero_mul] at x
    exact (not_le_of_gt (by positivity)) x)
  have a1 : 16*2^h*2^(j+42) = 2^(h+j+46) := by
    rw [show 16 = (2:ℕ)^4 from rfl,← pow_add,← pow_add]
    congr 1
    omega
  obtain ⟨g,ng,p,q⟩ := choose_groups (2^h) (2^(j+42)) (n:=n) (by positivity)
    (by positivity) (by rw [a1];exact lo)
  have : Nonempty (Fin g) := ⟨⟨0,ng⟩⟩
  rw [← pow_add 2 14] at y
  have v := anchor_fits y (l:=j+42) (by omega)
  have t := price_small (t:=2^14*2^(2*j+1)) (w:=2^10*2^(2*j+1)) (h:=h) (l:=j+42)
    (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)) (by omega) (by omega)
  obtain ⟨cost,room⟩ := shared_room ng v t p
  apply grid_wire_price x q
  have u1 : 2 ≤ 2^(2*j) := (show 2 ≤ 2^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have w1 : 2*2^(2*j) = 2^(2*j+1) := by rw [pow_succ,mul_comm]
  have w2 : forceRate (2^(2*j)) * 2^24 ≤ 2^(2*(j+42)) := by
    unfold forceRate
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have wide : 2^256 ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have p' := rank_shared (G:=Fin g) u1 wide w1 w2 (by omega) f b e (by omega) (by omega)
    (K:=n/2) (by rw [f];exact cost) (W:=Fin n)
    (by rw [f,Fintype.card_fin,Fintype.card_fin];exact room) z sb mb mp
  rwa [Fintype.card_fin] at p'

end

end MonotoneClique

#print axioms MonotoneClique.shared_price
#print axioms MonotoneClique.price_small
#print axioms MonotoneClique.shared_room
#print axioms MonotoneClique.choose_groups
#print axioms MonotoneClique.anchor_fits
#print axioms MonotoneClique.grid_wire_price
#print axioms MonotoneClique.grid_weights
#print axioms MonotoneClique.mixed_grid
#print axioms MonotoneClique.combined_trade
#print axioms MonotoneClique.mixed_graph
#print axioms MonotoneClique.rank_grid
