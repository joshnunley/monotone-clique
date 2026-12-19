import Encoding
import Certificates
import Verifier
import DirectSum

noncomputable section
open scoped Classical
open Finset
namespace MonotoneClique

/-! ### Batches -/

section
variable {X S V M D G I A H W : Type} {p : Panel X S V} {f : Bit X}
    {c : X → I → Fin 2 → A}

/-- Disjoint induced matchings of a common size in a bipartite graph. -/
structure Batches (M I D : Type) where
  port : M → Fin 2 → I ↪ D
  induced : ∀ m n i (j : Fin 2 → I),
    (∀ s, port m s i = port n s (j s)) → m = n

abbrev Code (M G : Type) := M × (Fin 2 → G)

end

/-! ### Fetch -/

section
variable {M I D G A T : Type} (r : Batches M I D)

def fetch (p : I ↪ D) (u : I → A) (d : D) : Option A :=
  if h : ∃ i, p i = d then some (u h.choose) else none

theorem fetch_hit (p : I ↪ D) (u : I → A) (i : I) : fetch p u (p i) = some (u i) := by
  have h : ∃ j, p j = p i := ⟨i,rfl⟩
  rw [fetch,dif_pos h,p.injective h.choose_spec]

theorem fetch_miss (p : I ↪ D) (u : I → A) (d : D) (h : ¬∃ i, p i = d) : fetch p u d = none :=
  dif_neg h

theorem fetch_from {p : I ↪ D} {u : I → A} {d : D} {a : A} (h : fetch p u d = some a) :
    ∃ i, p i = d ∧ u i = a := by
  by_cases t : ∃ i, p i = d
  · obtain ⟨i,rfl⟩ := t
    rw [fetch_hit] at h
    exact ⟨i,rfl,Option.some.inj h⟩
  rw [fetch_miss _ _ _ t] at h
  contradiction

theorem Batches.identify {m n : M} (i : I)
    (a : ∃ j, r.port n 0 j = r.port m 0 i)
    (b : ∃ j, r.port n 1 j = r.port m 1 i) : m = n := by
  obtain ⟨j,h⟩ := a
  obtain ⟨l,u⟩ := b
  apply r.induced m n i (fun s => if s = 0 then j else l)
  intro s
  fin_cases s
  · exact h.symm
  exact u.symm

abbrev Shared (M G I A T : Type) := Code M G × Tablet I A T 2
abbrev Desk (D T : Type) := Fin 2 ⊕ (Fin 2 × D) ⊕ D ⊕ T
abbrev Card (M G D A T : Type) :=
  (Fin 2 × M × G) ⊕ ((Fin 2 × D) × Option (G × A)) ⊕ (D × Option A) ⊕ (T × F₂)

def Batches.viewAt (x : Shared M G I A T) (s : Fin 2) :=
  fetch (r.port x.1.1 s) (fun i => (x.1.2 s, x.2.1 i s))

def Batches.mirror (x : Shared M G I A T) :=
  fetch (r.port x.1.1 0) (fun i => x.2.1 i 1)

def Batches.exhibit (x : Shared M G I A T) : Desk D T → Card M G D A T
  | .inl i => .inl (i,x.1.1,x.1.2 i)
  | .inr (.inl v) => .inr (.inl (v,r.viewAt x v.1 v.2))
  | .inr (.inr (.inl d)) => .inr (.inr (.inl (d,r.mirror x d)))
  | .inr (.inr (.inr t)) => .inr (.inr (.inr (t,x.2.2 t)))

theorem Batches.readAt (s : Fin 2) (d : D) (x y : Shared M G I A T)
    (h : r.exhibit x (.inr (.inl (s,d))) = r.exhibit y (.inr (.inl (s,d)))) :
    r.viewAt x s d = r.viewAt y s d := by simpa [exhibit] using h

theorem Batches.readMirror (d : D) (x y : Shared M G I A T)
    (h : r.exhibit x (.inr (.inr (.inl d))) = r.exhibit y (.inr (.inr (.inl d)))) :
    r.mirror x d = r.mirror y d := by simpa [exhibit] using h

end

/-! ### Combine -/

section
variable {M I D G A T : Type} (r : Batches M I D)

theorem Batches.match_right (x y z : Shared M G I A T) (e : y.1.1 = x.1.1) (d : D)
    (a : r.mirror z d = r.mirror y d)
    (i : I) (l : r.port x.1.1 0 i = d)
    (b : r.viewAt z 1 (r.port x.1.1 1 i) = r.viewAt x 1 (r.port x.1.1 1 i)) :
    r.mirror x d = r.mirror y d := by
  subst d
  unfold mirror at a ⊢
  unfold viewAt at b
  rw [e,fetch_hit] at a
  rw [fetch_hit] at b
  obtain ⟨j,hj,_⟩ := fetch_from a
  obtain ⟨k,hk,_⟩ := fetch_from b
  have h := r.identify i ⟨j,hj⟩ ⟨k,hk⟩
  rw [← h,fetch_hit] at a b
  rw [e,fetch_hit,fetch_hit,← a]
  exact congrArg some (congrArg Prod.snd (Option.some.inj b)).symm

theorem Batches.combine (w : Desk D T → Card M G D A T)
    (h : ∀ i j, ∃ x, r.exhibit x i = w i ∧ r.exhibit x j = w j) :
    ∃ x, r.exhibit x = w := by
  choose y e g using fun (s : Fin 2) => h (.inl s)
  let c := (y 0 (.inl 1)).1
  have anchor (s : Fin 2) : w (.inl s) = .inl (s,c.1,c.2 s) := by
    fin_cases s
    · exact (e 0 (.inl 1)).symm
    · exact (g 0 (.inl 1)).symm
  have eq (s : Fin 2) (i) : (y s i).1.1 = c.1 ∧ (y s i).1.2 s = c.2 s :=
    Prod.mk.inj (Prod.mk.inj (Sum.inl.inj ((e s i).trans (anchor s)))).2
  let data (s : Fin 2) (d : D) : Desk D T := .inr (.inl (s,d))
  let x : Shared M G I A T := (c,fun i s => (y s (data s (r.port c.1 s i))).2.1 i s,
    fun j => (y 0 (.inr (.inr (.inr j)))).2.2 j)
  have v (s : Fin 2) (d : D) : r.exhibit x (data s d) = w (data s d) := by
    rw [← g s (data s d)]
    suffices r.viewAt x s d = r.viewAt (y s (data s d)) s d by
      simp only [data,exhibit] at this ⊢
      rw [this]
    unfold viewAt
    rw [(eq s (data s d)).1,(eq s (data s d)).2]
    by_cases t : ∃ i, r.port c.1 s i = d
    · obtain ⟨i,rfl⟩ := t
      rw [fetch_hit,fetch_hit]
    rw [fetch_miss _ _ _ t,fetch_miss _ _ _ t]
  refine ⟨x,?_⟩
  funext i
  rcases i with t|⟨s,d⟩|d|j
  · exact (anchor t).symm
  · exact v s d
  · let b : Desk D T := .inr (.inr (.inl d))
    rw [← g 0 b]
    suffices r.mirror x d = r.mirror (y 0 b) d by
      simp only [b,exhibit] at this ⊢
      rw [this]
    by_cases t : ∃ i, r.port x.1.1 0 i = d
    · obtain ⟨i,hi⟩ := t
      obtain ⟨z,hz,fz⟩ := h b (data 1 (r.port x.1.1 1 i))
      exact r.match_right x (y 0 b) z (eq 0 b).1 d
        (r.readMirror _ _ _ (hz.trans (g 0 _).symm)) i hi
        (r.readAt _ _ _ _ (fz.trans (v _ _).symm))
    unfold mirror
    rw [(eq 0 b).1,fetch_miss _ _ _ t,fetch_miss _ _ _ t]
  exact g 0 (.inr (.inr (.inr j)))

def Batches.sharedPanel : Panel (Shared M G I A T) (Desk D T) (Card M G D A T) where
  slot := Sum.elim (fun p => .inl p.1) (Sum.elim (fun p => .inr (.inl p.1))
    (Sum.elim (fun p => .inr (.inr (.inl p.1))) (fun p => .inr (.inr (.inr p.1)))))
  tile := r.exhibit
  index := by rintro x (_|i|d|t) <;> rfl
  glue := r.combine

end

/-! ### Shared Cells -/

section
variable {M I D G A T : Type} (r : Batches M I D)
variable {S V : Type} {p : Panel (Shared M G I A T) S V}
  (b : Refines r.sharedPanel p)

theorem Batches.addressed (x y : Shared M G I A T) (i : I)
    (h : ∀ s, r.viewAt y s (r.port x.1.1 s i) = r.viewAt x s (r.port x.1.1 s i)) :
    x.1 = y.1 ∧ x.2.1 i = y.2.1 i := by
  unfold viewAt at h
  simp only [fetch_hit] at h
  have j (s) : ∃ u, r.port y.1.1 s u = r.port x.1.1 s i := by
    obtain ⟨u,e,_⟩ := fetch_from (h s)
    exact ⟨u,e⟩
  have z := r.identify i (j 0) (j 1)
  simp only [← z,fetch_hit,Option.some.injEq,Prod.mk.injEq] at h
  exact ⟨Prod.ext z (funext fun s => (h s).1.symm),funext fun s => (h s).2.symm⟩

def Batches.point (x : Shared M G I A T) (i : I) (s : Fin 2) :=
  p.tile x (b.lift (.inr (.inl (s,r.port x.1.1 s i))))

def Batches.window (x : Shared M G I A T) (i : I) : Edge V 2 :=
  ⟨univ.image (r.point b x i),by
    have e : Function.Injective (r.point b x i) := by
      intro s t h
      exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (b.lift.injective (p.indices h))))
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin]⟩

theorem Batches.member (x : Shared M G I A T) (i : I) (s : Fin 2) :
    r.point b x i s ∈ (r.window b x i).val := mem_image_of_mem _ (mem_univ s)

variable [Fintype S]

theorem Batches.cover (x : Shared M G I A T) (i : I) : (r.window b x i).val ⊆ p.row x := by
  intro v h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact p.inside x _

theorem Batches.agree {x y : Shared M G I A T} {i : I}
    (e : (r.window b x i).val ⊆ p.row y) : x.1 = y.1 ∧ x.2.1 i = y.2.1 i :=
  r.addressed x y i (fun s => r.readAt _ _ _ _ (b.recover _ y x (p.get (e (r.member b x i s)))))

def Batches.request (E : Edge V 2) (a : Code M G × I × (Fin 2 → A)) :=
  ∃ (x : Shared M G I A T) (i : I), r.window b x i = E ∧ a = (x.1,i,x.2.1 i)

theorem Batches.unique_request (E : Edge V 2) (a u : Code M G × I × (Fin 2 → A))
    (s : r.request b E a) (t : r.request b E u) : a = u := by
  obtain ⟨x,i,rfl,rfl⟩ := s
  obtain ⟨y,j,h,rfl⟩ := t
  obtain ⟨e,l⟩ := r.agree b (x:=x) (i:=i) (y:=y) (by rw [← h];exact r.cover b y j)
  have v := r.member b y j 0
  rw [h] at v
  obtain ⟨s,_,w⟩ := mem_image.mp v
  have t : (s,r.port x.1.1 s i) = (0,r.port y.1.1 0 j) :=
    Sum.inl.inj (Sum.inr.inj (b.lift.injective (p.indices w)))
  obtain ⟨rfl,d⟩ := Prod.mk.inj t
  rw [e] at d
  have := (r.port _ _).injective d
  rw [e,l,this]

end

/-! ### Shared Project -/

section
variable {M I D G A T : Type} (r : Batches M I D)
variable {S V : Type} {p : Panel (Shared M G I A T) S V}
  (b : Refines r.sharedPanel p)

def grouped (f : Bit (Shared M G I A T)) : Bit (Bit (Code M G × I × (Fin 2 → A))) :=
  fun z => ∃ x, f x ∧ ∀ i, z (x.1,i,x.2.1 i)

variable [Fintype S] {f : Bit (Shared M G I A T)}

def Batches.layout (f : Bit (Shared M G I A T)) (z : Bit (Code M G × I × (Fin 2 → A)))
    (E : Edge V 2) := (∃ x, f x ∧ E.val ⊆ p.row x) ∧ ∀ a, r.request b E a → z a

include b in
theorem Batches.projection (u : f ∈ p.shows) (l : 2 ≤ Fintype.card S) :
    Projects query (grouped f) entry (Clique V 2 (Fintype.card S)) := by
  refine ⟨r.layout b f,?_,fun E => literal query (r.request b E) (r.unique_request b E)⟩
  funext z
  apply propext
  constructor
  · rintro ⟨R,t,g⟩
    have e : 2 ≤ R.card := by omega
    obtain ⟨x,hx,o⟩ := p.decode u R t (by
      intro v hv w hw
      obtain ⟨E,⟨⟨x,hx,he⟩,_⟩,a,d⟩ := g.pair e le_rfl hv hw
      exact ⟨x,hx,he a,he d⟩)
    subst R
    exact ⟨x,hx,fun i => (g _ (r.cover b x i)).2 _ ⟨x,i,rfl,rfl⟩⟩
  rintro ⟨x,hx,e⟩
  refine ⟨p.row x,p.row_card x,fun E h => ⟨⟨x,hx,h⟩,?_⟩⟩
  rintro _ ⟨y,i,rfl,rfl⟩
  obtain ⟨v,w⟩ := r.agree b h
  rw [v,w]
  exact e i

variable [Fintype M] [Fintype G] [Fintype D] [Fintype A]
    [Fintype T] {W : Type} [Fintype W] {s t K : ℕ}

def deskSize (d a : ℕ) := 2+(2*d+(d+a))
def cardSize (m g d a t : ℕ) := 2*(m*g)+(2*d*(g*a+1)+(d*(a+1)+t*2))

theorem Batches.assemble (h : Makes r.sharedPanel.shows f s t)
    (u : deskSize (Fintype.card D) (Fintype.card T)+s ≤ K)
    (v : cardSize (Fintype.card M) (Fintype.card G) (Fintype.card D)
      (Fintype.card A) (Fintype.card T) + 4*s + K ≤ Fintype.card W)
    (d : 0 < Fintype.card D) :
    Projects query (grouped f) entry (Clique W 2 K) := by
  obtain ⟨T',U,it,iu,g,⟨a⟩,w,t',o,j⟩ := h.shown Set.Subset.rfl
  have l : 2 ≤ Fintype.card T' := by
    simp only [Desk,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at t'
    omega
  refine (r.projection a w l).trans (pad_reduction l (by decide) (o.trans ?_) ?_)
  · simpa only [Desk,deskSize,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using u
  have e : Fintype.card U + K ≤ Fintype.card W := by
    refine le_trans (Nat.add_le_add_right j K) ?_
    simpa only [Card,cardSize,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_option,show Fintype.card F₂ = 2 from ZMod.card _] using v
  omega

end

/-! ### Padding Names -/

section
variable {M I D G T F : Type} {m l t w : ℕ} (r : Batches M I D)
    [Field F] [Algebra F₂ F] (e : Module.Basis (Address 2 l) F₂ F) (g : I ↪ Symbol 2 l)

def Batches.word (d : D) (x : Shared M G I (Chunk l) T) (s : Fin 2) : Chunk l :=
  if s = 0 then ((r.viewAt x 0 d).map Prod.snd).getD 0 else (r.mirror x d).getD 0

def Batches.nameAt (d : D) (x : Shared M G I (Chunk l) T) : F :=
  e.equivFun.symm (joinWord ((fetch (r.port x.1.1 0) g d).getD 0) (r.word d x))

theorem Batches.nameOn (x : Shared M G I (Chunk l) T) (i : I) :
    r.nameAt e g (r.port x.1.1 0 i) x = encode e g (i,x.2.1 i) := by
  have a : r.word (r.port x.1.1 0 i) x = x.2.1 i := by
    funext s
    fin_cases s <;> simp [word,viewAt,mirror,fetch_hit]
  simp only [nameAt,a,encode,fetch_hit,Option.getD_some]

theorem Batches.nameOff (x : Shared M G I (Chunk l) T) (d : D)
    (a : ¬∃ i, r.port x.1.1 0 i = d) : r.nameAt e g d x = 0 := by
  have z : r.word d x = 0 := by
    funext s
    simp [word,viewAt,mirror,fetch_miss _ _ _ a]
  have u : joinWord (0 : Symbol 2 l) 0 = 0 := by
    funext i
    rcases i with ⟨i|i,j⟩ <;> rfl
  simp [nameAt,z,fetch_miss _ _ _ a,u]

theorem Batches.nameLit (d : D) (i : Address 2 l) :
    lights e (r.nameAt (T:=T) (G:=G) e g d) i ∈ r.sharedPanel.shows := by
  rcases i with ⟨j|j,k⟩
  · refine ⟨.inl 0,fun x y h => ?_⟩
    have u : x.1.1 = y.1.1 := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).1
    simp only [lights,digit,high,nameAt,LinearEquiv.apply_symm_apply,joinWord,u,Sum.elim_inl]
  by_cases a : j = 0
  · refine ⟨.inr (.inl (0,d)),fun x y h => ?_⟩
    simp only [lights,digit,high,nameAt,LinearEquiv.apply_symm_apply,joinWord,Sum.elim_inr,
      word,if_pos a,r.readAt _ _ x y h]
  refine ⟨.inr (.inr (.inl d)),fun x y h => ?_⟩
  simp only [lights,digit,high,nameAt,LinearEquiv.apply_symm_apply,joinWord,Sum.elim_inr,
    word,if_neg a,r.readMirror _ x y h]

def sharedProposal (j : Fin m)
    (x : Shared M G I (Chunk l) (Fin m × Address 2 l)) : F := proposal e j x.2

theorem Batches.proposalLit (j : Fin m) (d : Address 2 l) :
    lights e (sharedProposal (M:=M) (G:=G) (I:=I) e j) d ∈ r.sharedPanel.shows := by
  refine ⟨.inr (.inr (.inr (j,d))),fun x y h => ?_⟩
  simp only [lights,digit,high,sharedProposal,proposal,LinearEquiv.apply_symm_apply]
  have z : x.2.2 (j,d) = y.2.2 (j,d) := by simpa [sharedPanel,exhibit] using h
  rw [z]

end

/-! ### Names Sum -/

section
variable {M I D G T F : Type} {m l t w : ℕ} (r : Batches M I D)
    [Field F] [Algebra F₂ F] (e : Module.Basis (Address 2 l) F₂ F) (g : I ↪ Symbol 2 l)
variable [CharP F 2] [Fintype I] [Fintype D]

theorem Batches.name_sum (x : Shared M G I (Chunk l) T)
    (di : 2 ∣ Fintype.card I) (dd : 2 ∣ Fintype.card D) :
    ∑ d, moments m (r.nameAt e g d x) = ∑ i, moments m (encode e g (i,x.2.1 i)) := by
  let S := univ.map (r.port x.1.1 0)
  have j : 2 ∣ (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,show S.card = Fintype.card I by
      unfold S; rw [card_map,card_univ]]
    exact Nat.dvd_sub dd di
  have h : ∑ d ∈ univ \ S, moments m (r.nameAt e g d x) = 0 := by
    calc
      _ = ∑ _d ∈ univ \ S, moments m (0 : F) := by
        apply sum_congr rfl
        intro d hd
        apply congrArg _
        exact r.nameOff e g x d (by
          rintro ⟨i,rfl⟩
          exact (mem_sdiff.mp hd).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
      _ = 0 := by
        rw [sum_const,← Nat.cast_smul_eq_nsmul F]
        obtain ⟨n,hn⟩ := j
        rw [hn,Nat.cast_mul,CharP.cast_eq_zero F 2,zero_mul,zero_smul]
  rw [← sum_sdiff (subset_univ S),h,zero_add,sum_map]
  simp only [r.nameOn]

theorem Batches.name_spec (d : Fin (2*t+w) → F) (b : Fin w → F)
    (di : 2 ∣ Fintype.card I) (dd : 2 ∣ Fintype.card D) :
    grouped (witness (r.nameAt e g) (sharedProposal e) d b) =
      copies (Code M G) (Feasible (labels t w (encode e g) d) b) := by
  rw [← certificate_spec e]
  funext z
  apply propext
  constructor
  · rintro ⟨x,⟨h,s⟩,u⟩
    rw [r.name_sum e g x di dd] at h
    exact ⟨x.1,x.2,⟨h,s⟩,u⟩
  rintro ⟨i,y,⟨h,s⟩,u⟩
  exact ⟨(i,y),⟨by rw [r.name_sum e g (i,y) di dd];exact h,s⟩,u⟩

end

/-! ### Shared Verify -/

section
variable {W M I D G T F : Type} {K h m l t w : ℕ} (r : Batches M I D)
    [Field F] [Algebra F₂ F] (e : Module.Basis (Address 2 l) F₂ F) (g : I ↪ Symbol 2 l)
variable [CharP F 2] [Fintype I] [Fintype D]

def verifyBits (l t : ℕ) := 2*t*(4*l)
def tableCost (h l t w : ℕ) := deskSize (2^h) (verifyBits l t)+quickCheck h (2*t) w (4*l)
def sharedCost (h l t w m g : ℕ) :=
  cardSize m g (2^h) (2^l) (verifyBits l t)+4*quickCheck h (2*t) w (4*l)

include r in
theorem shared_verifier [Fintype F] [Fintype M] [Nonempty M] [Nonempty G] [Fintype G]
    [Fintype W] [Nonempty I]
    (many : 2^(h+3) ≤ Fintype.card F) (rows : Fintype.card D = 2^h)
    (bound : 2*Fintype.card I+w ≤ 2^(h+2)) (d : Fin (2*Fintype.card I+w) → F) (b : Fin w → F)
    (di : 2 ∣ Fintype.card I) (nz : 0 < h)
    (u : tableCost h l (Fintype.card I) w ≤ K)
    (v : sharedCost h l (Fintype.card I) w (Fintype.card M) (Fintype.card G) + K ≤ Fintype.card W)
    : Projects query (copies (Code M G) (Feasible (labels (Fintype.card I) w (encode e g) d) b))
        entry (Clique W 2 K) := by
  rw [← r.name_spec e g d b di (by rw [rows];exact dvd_pow_self _ nz.ne')]
  have check := quick_verifier many rows.le bound d b e
    (Panel.fixed (r.sharedPanel (G:=G) (A:=Chunk l) (T:=Fin (2*Fintype.card I) × Address 2 l)))
    (r.nameLit e g) (r.proposalLit e)
  simp only [address_card] at check
  refine r.assemble check ?_ ?_ (by rw [rows]; positivity)
  · simpa only [tableCost,verifyBits,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,rows] using u
  simpa only [sharedCost,verifyBits,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,rows,chunk_card] using v

end

/-! ### Mixed Shared -/

section
variable {k j w l K s r m : ℕ}

theorem mixed_shared {I M D G W : Type} [Fintype W] [Fintype I] [Nonempty I]
    [Nonempty M] [Nonempty G] [Fintype M] [Fintype D] [Fintype G]
    (hw : 2 ≤ k) (w : 2^256 ≤ k) (scale : 2*k = 2^j)
    (digits : forceRate k * 2^24 ≤ 2^(2*l)) (many : j+60 ≤ 2*l)
    (rows : Fintype.card I = 2^14*2^j)
    (b : Batches M I D) {H : ℕ} (addr : Fintype.card D = 2^H) (lo : j+14 ≤ H) (hi : H+3 ≤ 4*l)
    (u : tableCost H l (Fintype.card I) (2^10*2^j) ≤ K)
    (t : sharedCost H l (Fintype.card I) (2^10*2^j) (Fintype.card M) (Fintype.card G) + K ≤ Fintype.card W)
    (z : MixedCoins entry (Clique W 2 K) s r m) (sb : s ≤ 2^k) (mb : r ≤ k) (mp : m ≤ k^16) :
    Fintype.card M * Fintype.card G ^ 2 * k^2 ≤ mixedFactor*m := by
  obtain ⟨E,fE,al,fE',ch,⟨e⟩,f⟩ := scalar_exists 2 l (by omega)
  have a : Fintype.card I = 2^(j+14) := by rw [rows,pow_add 2 j 14,mul_comm]
  have v : 2^60*(2*k) ≤ Fintype.card (Symbol 2 l) := by
    rw [symbol_count,scale,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(H+3) ≤ Fintype.card E := by
    rw [f,symbol_count,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨φ,hφ⟩ := basis_vector e (by rw [address_card];omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Symbol 2 l) by omega)
  have i : Fintype.card I = 2^14*(2*k) := by rw [scale,rows]
  rw [← symbol_count] at digits
  have l1 := scale_lists (show 2 ≤ 2*k by omega) i (r:=2^10*2^j) (by rw [scale]) v f
  obtain ⟨d,c,_,_,_,_,_,_,x,x',o,pos,neg⟩ := (labels_free _ _ (encode_inj e g)).test_at
    (by unfold forceRate;omega) digits l1 (fieldParity _ φ hφ)
  have h : Window x x' k := ⟨o,hw⟩
  have pr := shared_verifier (G:=G) b e g y addr (w:=2^10*2^j) (by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.add_le_add_right lo 2))
    rw [pow_add 2 (j+14) 2,← a,rows]
    omega) d c (by rw [a];exact dvd_pow_self _ (by omega)) (by omega) (K:=K) (W:=W) u t
  have o := h.random_via w pr z pos (fun i v => neg i (feasible_implies v)) (by
    rintro ⟨j,g,_⟩
    exact g (Classical.arbitrary I)) sb mb mp
  simpa only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using o

end

/-! ### Ranked Shared -/

section
variable {k j w l K s r m q : ℕ}

theorem rank_shared {I M D G W : Type} [Fintype W] [Fintype I] [Nonempty I]
    [Nonempty M] [Nonempty G] [Fintype M] [Fintype D] [Fintype G]
    (hw : 2 ≤ k) (w : 2^256 ≤ k) (scale : 2*k = 2^j)
    (digits : forceRate k * 2^24 ≤ 2^(2*l)) (many : j+60 ≤ 2*l)
    (rows : Fintype.card I = 2^14*2^j)
    (b : Batches M I D) {H : ℕ} (addr : Fintype.card D = 2^H) (lo : j+14 ≤ H) (hi : H+3 ≤ 4*l)
    (u : tableCost H l (Fintype.card I) (2^10*2^j) ≤ K)
    (t : sharedCost H l (Fintype.card I) (2^10*2^j) (Fintype.card M) (Fintype.card G) + K ≤ Fintype.card W)
    (z : RankedCoins entry (Clique W 2 K) s r m q) (sb : s ≤ 2^k) (mb : r ≤ k) (mp : m ≤ k^16) :
    Fintype.card M * Fintype.card G ^ 2 * k^2 ≤ mixedFactor*(2^q*(k^2+m)) := by
  obtain ⟨E,fE,al,fE',ch,⟨e⟩,f⟩ := scalar_exists 2 l (by omega)
  have a : Fintype.card I = 2^(j+14) := by rw [rows,pow_add 2 j 14,mul_comm]
  have v : 2^60*(2*k) ≤ Fintype.card (Symbol 2 l) := by
    rw [symbol_count,scale,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : 2^(H+3) ≤ Fintype.card E := by
    rw [f,symbol_count,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨φ,hφ⟩ := basis_vector e (by rw [address_card];omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Symbol 2 l) by omega)
  have i : Fintype.card I = 2^14*(2*k) := by rw [scale,rows]
  rw [← symbol_count] at digits
  have l1 := scale_lists (show 2 ≤ 2*k by omega) i (r:=2^10*2^j) (by rw [scale]) v f
  obtain ⟨d,c,_,_,_,_,_,_,x,x',o,pos,neg⟩ := (labels_free _ _ (encode_inj e g)).test_at
    (by unfold forceRate;omega) digits l1 (fieldParity _ φ hφ)
  have h : Window x x' k := ⟨o,hw⟩
  have pr := shared_verifier (G:=G) b e g y addr (w:=2^10*2^j) (by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.add_le_add_right lo 2))
    rw [pow_add 2 (j+14) 2,← a,rows]
    omega) d c (by rw [a];exact dvd_pow_self _ (by omega)) (by omega) (K:=K) (W:=W) u t
  have o := h.funded_via w pr z pos (fun i v => neg i (feasible_implies v)) (by
    rintro ⟨j,g,_⟩
    exact g (Classical.arbitrary I)) sb mb mp
  simpa only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using o

end

end MonotoneClique

#print axioms MonotoneClique.fetch_hit
#print axioms MonotoneClique.fetch_miss
#print axioms MonotoneClique.fetch_from
#print axioms MonotoneClique.Batches.identify
#print axioms MonotoneClique.Batches.readAt
#print axioms MonotoneClique.Batches.readMirror
#print axioms MonotoneClique.Batches.match_right
#print axioms MonotoneClique.Batches.combine
#print axioms MonotoneClique.Batches.addressed
#print axioms MonotoneClique.Batches.member
#print axioms MonotoneClique.Batches.cover
#print axioms MonotoneClique.Batches.agree
#print axioms MonotoneClique.Batches.unique_request
#print axioms MonotoneClique.Batches.projection
#print axioms MonotoneClique.Batches.assemble
#print axioms MonotoneClique.Batches.nameOn
#print axioms MonotoneClique.Batches.nameOff
#print axioms MonotoneClique.Batches.nameLit
#print axioms MonotoneClique.Batches.proposalLit
#print axioms MonotoneClique.Batches.name_sum
#print axioms MonotoneClique.Batches.name_spec
#print axioms MonotoneClique.shared_verifier
#print axioms MonotoneClique.mixed_shared
#print axioms MonotoneClique.rank_shared
