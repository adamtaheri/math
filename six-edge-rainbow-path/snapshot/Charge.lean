import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Discharging for a six-edge rainbow path

The main theorem `Rainbow6.Charge.edge_bound` proves the edge bound from local
hypotheses on a finite simple graph. The hypotheses are stated explicitly in
`Local`. In particular the finite neighborhood exclusions are inputs to this
file. There is no bound on the number of colors or on the maximum degree.
-/

namespace Rainbow6.Charge

open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Low neighbors have degree at most five. -/
def low (v : V) := (G.neighborFinset v).filter fun x => G.degree x ≤ 5

/-- High neighbors have degree at least seven. -/
def high (x : V) := (G.neighborFinset x).filter fun v => 7 ≤ G.degree v

/-- Number of neighbors of degree at least six. -/
def m (v : V) := ((G.neighborFinset v).filter fun x => ¬ G.degree x ≤ 5).card

/-- Other high neighbors of x, with the center v excluded. -/
def others (v x : V) := (high G x).erase v

/-- Low neighbors shared by v and a distinct high vertex u. -/
def common (v u : V) := (low G v).filter fun x => u ∈ others G v x

/-- Low neighbors of v that have at least two high neighbors. -/
def shared (v : V) := (low G v).filter fun x => 2 ≤ (high G x).card

/-- Intersection of two pairs of colors. -/
def hits (a b c d : C) : Prop := a = c ∨ a = d ∨ b = c ∨ b = d

variable [DecidableEq C] (col : V → V → C)

/-- Low neighbors x for which a spoke v-x-u has second color b. -/
def second (v : V) (b : C) :=
  (low G v).filter fun x => ∃ u ∈ others G v x, col u x = b

/-- The local input to the discharging proof. The argument only uses colors
on actual edges. A spoke v-x-u is represented by x ∈ common G v u, with
its two colors read from v and u respectively. -/
structure Local : Prop where
  minDegree : ∀ x, 4 ≤ G.degree x
  proper : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y
  symm : ∀ v x, G.Adj v x → col v x = col x v
  six : ∀ v, 7 ≤ G.degree v → m G v ≤ 6
  pair : ∀ v u, 7 ≤ G.degree v → (common G v u).Nonempty →
    m G v ≤ 2 + (if G.Adj v u then 1 else 0) ∧
    (m G v = 3 → (common G v u).card ≤ 4 ∧
      ((common G v u).filter fun x => G.degree x = 5).card ≤ 1)
  eight : ∀ v u, 7 ≤ G.degree v → (common G v u).card ≤ 8
  five : ∀ v b, 7 ≤ G.degree v → (second G col v b).card ≤ 5
  intersect : ∀ v u w x y, 7 ≤ G.degree v →
    x ∈ common G v u → y ∈ common G v w → u ≠ w →
    hits (col v x) (col u x) (col v y) (col w y)

variable {G col} {x y v u w : V}

omit [DecidableEq V] in
private lemma low_mem (hx : x ∈ low G v) : G.Adj v x ∧ G.degree x ≤ 5 :=
  ⟨(G.mem_neighborFinset v x).mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

omit [DecidableEq V] in
private lemma high_mem (hv : v ∈ high G x) : G.Adj x v ∧ 7 ≤ G.degree v :=
  ⟨(G.mem_neighborFinset x v).mp (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩

omit [DecidableEq V] in
private lemma center (hv : 7 ≤ G.degree v) (hx : x ∈ low G v) : v ∈ high G x :=
  mem_filter.mpr ⟨(G.mem_neighborFinset x v).mpr (low_mem hx).1.symm, hv⟩

private lemma ends (hx : x ∈ common G v u) :
    x ∈ low G v ∧ v ≠ u ∧ G.Adj u x ∧ 7 ≤ G.degree u := by
  obtain ⟨h, h'⟩ := mem_filter.mp hx
  obtain ⟨hne, hu⟩ := mem_erase.mp h'
  exact ⟨h, hne.symm, (high_mem hu).1.symm, (high_mem hu).2⟩

private lemma other_card (hv : 7 ≤ G.degree v) (hx : x ∈ low G v) :
    (others G v x).card = (high G x).card - 1 :=
  card_erase_of_mem (center hv hx)

private lemma shared_witness (hv : 7 ≤ G.degree v) (hx : x ∈ shared G v) :
    ∃ u, x ∈ common G v u := by
  obtain ⟨hl, hk⟩ := mem_filter.mp hx
  have hp : 0 < (others G v x).card := by rw [other_card hv hl]; omega
  obtain ⟨u, hu⟩ := card_pos.mp hp
  exact ⟨u, mem_filter.mpr ⟨hl, hu⟩⟩

private lemma low_inj (L : Local G col) {s : Finset V} (hs : s ⊆ low G v) :
    Set.InjOn (col v) (↑s : Set V) := by
  intro a ha b hb
  exact L.proper v a b (low_mem (hs ha)).1 (low_mem (hs hb)).1

private lemma common_inj (L : Local G col) :
    Set.InjOn (col u) (↑(common G v u) : Set V) := by
  intro a ha b hb
  exact L.proper u a b (ends ha).2.2.1 (ends hb).2.2.1

private lemma exclusive (hv : 7 ≤ G.degree v)
    (hx : x ∈ low G v) (h : ∀ u w, x ∈ common G v u → x ∈ common G v w → u = w) :
    (high G x).card ≤ 2 := by
  have ht : (others G v x).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact h a b (mem_filter.mpr ⟨hx, ha⟩) (mem_filter.mpr ⟨hx, hb⟩)
  rw [other_card hv hx] at ht
  omega

/- A unit is scaled by 60. Capping the transfer at one unit discards
surplus from degree-four vertices with just one high neighbor. -/
def give (d k : ℕ) := min 60 (60 * (6 - d) / k)
def lost (d k : ℕ) := 60 - give d k
def fee (d : ℕ) := 10 + if d = 5 then 20 else 0

private lemma rate {d k : ℕ} (hd : 4 ≤ d) (hd' : d ≤ 5) (hk : 1 ≤ k) (hk' : k ≤ d) :
    lost d k ≤ 48 ∧ (k ≤ 2 → lost d k ≤ 30) ∧ lost d k ≤ (k - 1) * fee d := by
  rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> decide
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide

def loss (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  lost (G.degree x) (high G x).card

private lemma loss_bounds (L : Local G col) (hv : 7 ≤ G.degree v) (hx : x ∈ low G v) :
    loss G x ≤ 48 ∧ ((high G x).card ≤ 2 → loss G x ≤ 30) ∧
    loss G x ≤ (others G v x).card * fee (G.degree x) := by
  rw [other_card hv hx]
  apply rate (L.minDegree x) (low_mem hx).2
  · exact card_pos.mpr ⟨v, center hv hx⟩
  · exact (card_le_card (filter_subset _ _)).trans_eq (G.card_neighborFinset_eq_degree x)

omit [Fintype V] [DecidableEq V] in
private lemma sum_cap {s : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ s, f x ≤ n) :
    ∑ x ∈ s, f x ≤ s.card * n := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using s.sum_le_card_nsmul f n h

omit [Fintype V] [DecidableEq V] in
private lemma sum_bonus {s : Finset V} {f : V → ℕ} {p : V → Prop} [DecidablePred p]
    {a b : ℕ} (h : ∀ x ∈ s, f x ≤ a + if p x then b else 0) :
    ∑ x ∈ s, f x ≤ s.card * a + (s.filter p).card * b := by
  have h' := sum_le_sum h
  rw [sum_add_distrib, ← sum_filter p (fun _ => b), sum_const, sum_const] at h'
  simpa only [nsmul_eq_mul, Nat.cast_id] using h'

/-! ## At least three neighbors of degree at least six -/

private lemma other_subset (L : Local G col) (hv : 7 ≤ G.degree v) (hm : 3 ≤ m G v)
    (hx : x ∈ low G v) : others G v x ⊆ high G v := by
  intro u hu
  have hs : x ∈ common G v u := mem_filter.mpr ⟨hx, hu⟩
  have h := (L.pair v u hv ⟨x, hs⟩).1
  have ha : G.Adj v u := by
    by_contra hn
    rw [ite_eq_right hn] at h
    omega
  exact mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr ha, (ends hs).2.2.2⟩

/-- Each common low neighbor costs 10, with a surcharge of 20 for degree five.
The pair bound allows at most four such neighbors, at most one of degree five. -/
private lemma cost_at (L : Local G col) (hv : 7 ≤ G.degree v) (hm : 3 ≤ m G v) (u : V) :
    ∑ x ∈ common G v u, fee (G.degree x) ≤ if m G v = 3 then 60 else 0 := by
  by_cases h : (common G v u).Nonempty
  · obtain ⟨ha, hb⟩ := L.pair v u hv h
    have he : m G v = 3 := by split at ha <;> omega
    rw [ite_eq_left he]
    obtain ⟨hc, hd⟩ := hb he
    have bound := sum_bonus (s := common G v u) (f := fun x => fee (G.degree x))
      (p := fun x => G.degree x = 5) (a := 10) (b := 20) (fun _ _ => le_rfl)
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact Nat.zero_le _

private lemma dense_loss (L : Local G col) (hv : 7 ≤ G.degree v) (hm : 3 ≤ m G v) :
    (∑ x ∈ low G v, loss G x) + m G v * 60 ≤ 360 := by
  have hcard : (high G v).card ≤ m G v := by
    apply card_le_card
    intro y hy
    obtain ⟨h, hd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h, by omega⟩
  have hsum : ∑ x ∈ low G v, loss G x ≤
      (high G v).card * (if m G v = 3 then 60 else 0) := by
    calc
      _ ≤ ∑ x ∈ low G v, ∑ u ∈ high G v,
          if u ∈ others G v x then fee (G.degree x) else 0 := by
        apply sum_le_sum
        intro x hx
        rw [← sum_filter (fun u => u ∈ others G v x) (fun _ => fee (G.degree x)),
          filter_mem_eq_of_subset (other_subset L hv hm hx), sum_const, nsmul_eq_mul,
          Nat.cast_id]
        exact (loss_bounds L hv hx).2.2
      _ = ∑ u ∈ high G v, ∑ x ∈ common G v u, fee (G.degree x) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => (sum_filter _ _).symm
      _ ≤ _ := sum_cap fun u _ => cost_at L hv hm u
  have h6 := L.six v hv
  split at hsum <;> omega

/-! ## From the loss estimate to the edge bound -/

def transfer (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) :=
  if v ∈ high G x then give (G.degree x) (high G x).card else 0

private lemma outgoing (x : V) :
    (∑ v, transfer G x v) ≤ 60 * (6 - G.degree x) := by
  unfold transfer
  rw [Fintype.sum_ite_mem (high G x) (fun _ => give (G.degree x) (high G x).card),
    sum_const, nsmul_eq_mul, Nat.cast_id]
  exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)

private lemma incoming (hv : 7 ≤ G.degree v) :
    (low G v).card * 60 ≤ (∑ x ∈ low G v, loss G x) + ∑ x, transfer G x v := by
  have hfull : (∑ x ∈ low G v, loss G x) + (∑ x ∈ low G v, transfer G x v)
      = (low G v).card * 60 := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro x hx
    unfold loss lost transfer give
    rw [ite_eq_left (center hv hx), Nat.sub_add_cancel (min_le_left _ _)]
  rw [← hfull]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _

private lemma balance (v : V)
    (localBound : 7 ≤ G.degree v → (∑ x ∈ low G v, loss G x) + m G v * 60 ≤ 360) :
    60 * G.degree v + (∑ u, transfer G v u) ≤ 360 + ∑ x, transfer G x v := by
  have hout := outgoing (G := G) v
  by_cases hv : 7 ≤ G.degree v
  · have hcount : (low G v).card + m G v = G.degree v :=
      (card_filter_add_card_filter_not (s := G.neighborFinset v) (fun x => G.degree x ≤ 5)).trans
        (G.card_neighborFinset_eq_degree v)
    have hin := incoming hv
    have hbudget := localBound hv
    omega
  · omega

private lemma handshake
    (localBound : ∀ v, 7 ≤ G.degree v → (∑ x ∈ low G v, loss G x) + m G v * 60 ≤ 360) :
    G.edgeFinset.card ≤ 3 * Fintype.card V := by
  have ht := sum_le_sum (s := univ) (fun v _ => balance v (localBound v))
  have swap : (∑ v, ∑ x, transfer G x v) = ∑ x, ∑ v, transfer G x v := sum_comm
  rw [sum_add_distrib, sum_add_distrib, swap, ← mul_sum, G.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at ht
  omega

/-! ## Color pairs around one center -/

/- A pairwise intersecting family of two-element sets has a common
element or all its entries lie in a set of at most three elements. -/
omit [DecidableEq C] in
private lemma star_or_triangle (R : C → C → Prop)
    (he : ∃ a b, R a b)
    (hp : ∀ a b c d, R a b → R c d → hits a b c d) :
    (∃ t, ∀ a b, R a b → a = t ∨ b = t) ∨
    (∃ a b c, ∀ p q, R p q → p = a ∨ p = b ∨ p = c) := by
  obtain ⟨a, b, hab⟩ := he
  by_cases hs : ∃ t, ∀ x y, R x y → x = t ∨ y = t
  · exact Or.inl hs
  have avoid : ∀ t, ∃ x y, R x y ∧ x ≠ t ∧ y ≠ t := by
    intro t
    by_contra h
    apply hs
    refine ⟨t, fun x y hxy => ?_⟩
    by_cases hxt : x = t
    · exact Or.inl hxt
    · exact Or.inr (Classical.byContradiction fun hn => h ⟨x, y, hxy, hxt, hn⟩)
  obtain ⟨c, d, hcd, hca, hda⟩ := avoid a
  obtain ⟨e, f, hef, heb, hfb⟩ := avoid b
  have h₁ := hp a b c d hab hcd
  have h₂ := hp a b e f hab hef
  have h₃ := hp c d e f hcd hef
  right
  by_cases hbc : b = c
  · refine ⟨a, b, d, fun p q hpq => ?_⟩
    have h₄ := hp a b p q hab hpq
    have h₅ := hp c d p q hcd hpq
    have h₆ := hp e f p q hef hpq
    unfold hits at *
    grind only
  · refine ⟨a, b, c, fun p q hpq => ?_⟩
    have h₄ := hp a b p q hab hpq
    have h₅ := hp c d p q hcd hpq
    have h₆ := hp e f p q hef hpq
    unfold hits at *
    grind only

private lemma one_second (L : Local G col) (hv : 7 ≤ G.degree v)
    (b : C) (hb : ∀ x u, x ∈ common G v u → col v x = b ∨ col u x = b) :
    (shared G v).card ≤ 6 ∧ ((shared G v).filter fun x => 2 < (high G x).card).card ≤ 1 := by
  have hinit : ∀ s : Finset V, s ⊆ low G v → (∀ x ∈ s, col v x = b) → s.card ≤ 1 := by
    intro s hs he
    exact card_le_one.mpr fun x hx y hy => low_inj L hs hx hy ((he x hx).trans (he y hy).symm)
  constructor
  · have h₁ : ((shared G v).filter fun x => col v x = b).card ≤ 1 :=
      hinit _ ((filter_subset _ _).trans (filter_subset _ _)) fun _ hx => (mem_filter.mp hx).2
    have h₂ : ((shared G v).filter fun x => ¬col v x = b) ⊆ second G col v b := by
      intro x hx
      obtain ⟨hs, hn⟩ := mem_filter.mp hx
      obtain ⟨u, hu⟩ := shared_witness hv hs
      exact mem_filter.mpr ⟨(ends hu).1, u, (mem_filter.mp hu).2, (hb x u hu).resolve_left hn⟩
    have h₃ := (card_le_card h₂).trans (L.five v b hv)
    have h₄ := card_filter_add_card_filter_not (s := shared G v) (fun x => col v x = b)
    omega
  · apply hinit _ ((filter_subset _ _).trans (filter_subset _ _))
    intro x hx
    obtain ⟨hs, hk⟩ := mem_filter.mp hx
    by_contra hn
    have ht : (high G x).card ≤ 2 := by
      apply exclusive hv (mem_filter.mp hs).1
      intro u w hu hw
      have au := (ends hu).2.2.1
      have aw := (ends hw).2.2.1
      apply L.proper x u w au.symm aw.symm
      rw [← L.symm u x au, ← L.symm w x aw, (hb x u hu).resolve_left hn,
        (hb x w hw).resolve_left hn]
    omega

private lemma label_bound (L : Local G col) (s : Finset C)
    (h : ∀ x ∈ shared G v, col v x ∈ s) : (shared G v).card ≤ s.card :=
  card_le_card_of_injOn (col v) (fun _ hx => h _ hx) (low_inj L (filter_subset _ _))

private lemma pair_cover (L : Local G col) {a b : C}
    (h : ∀ x ∈ common G v u, hits (col v x) (col u x) a b) :
    (common G v u).card ≤ 4 := by
  let A := (common G v u).filter fun x => col v x ∈ ({a,b} : Finset C)
  let B := (common G v u).filter fun x => col u x ∈ ({a,b} : Finset C)
  have ha : A.card ≤ 2 := by
    refine (card_le_card_of_injOn (col v) (t := {a,b}) ?_ ?_).trans card_le_two
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact low_inj L ((filter_subset _ _).trans (filter_subset _ _))
  have hb : B.card ≤ 2 := by
    refine (card_le_card_of_injOn (col u) (t := {a,b}) ?_ ?_).trans card_le_two
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro x hx y hy
      exact common_inj L (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hs : common G v u ⊆ A ∪ B := by
    intro x hx
    have hh := h x hx
    simp only [A, B, mem_union, mem_filter, mem_insert, mem_singleton, hx, true_and]
    unfold hits at hh
    grind only
  have hsize := (card_le_card hs).trans (card_union_le A B)
  omega

/-- Three sufficient cardinality patterns for the small-m case. -/
private def Small (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  (shared G v).card ≤ 5 ∨
  ((shared G v).card ≤ 8 ∧ ∀ x ∈ shared G v, (high G x).card ≤ 2) ∨
  ((shared G v).card ≤ 6 ∧ ((shared G v).filter fun x => 2 < (high G x).card).card ≤ 1)

/- Two disjoint pairs must have the same outer endpoint u. Every other
outer endpoint uses only the four displayed colors. If z is a low neighbor
not attached to u, its first color cannot be a first color at u. One of
the disjoint pairs must therefore consume that color as a second color.
The lows outside the four colors have only one second color left. -/
private lemma disjoint_pairs (L : Local G col) (hv : 7 ≤ G.degree v)
    (hx : x ∈ common G v u) (hy : y ∈ common G v u)
    (hd : ¬hits (col v x) (col u x) (col v y) (col u y)) : Small G v := by
  by_cases hall : shared G v ⊆ common G v u
  · by_cases hone : ∀ z w, z ∈ common G v w → w = u
    · right; left
      refine ⟨(card_le_card hall).trans (L.eight v u hv), fun z hz => ?_⟩
      exact exclusive hv (mem_filter.mp hz).1 fun a b ha hb =>
        (hone z a ha).trans (hone z b hb).symm
    · obtain ⟨z, h⟩ := Classical.not_forall.mp hone
      obtain ⟨w, h'⟩ := Classical.not_forall.mp h
      have hz : z ∈ common G v w := Classical.byContradiction fun hn =>
        h' (fun p => (hn p).elim)
      have hne : w ≠ u := fun he => h' (fun _ => he)
      have hs := pair_cover L (v := v) (u := u) (a := col v z) (b := col w z)
        (fun i hi => L.intersect v u w i z hv hi hz hne.symm)
      left
      exact (card_le_card hall).trans (hs.trans (by decide))
  obtain ⟨z, hsz, hzu⟩ := Finset.not_subset.mp hall
  obtain ⟨w, hz⟩ := shared_witness hv hsz
  have hne : w ≠ u := by rintro rfl; contradiction
  let T : Finset C := {col v x, col u x, col v y, col u y}
  have confined : ∀ i j, i ∈ common G v j → j ≠ u → col v i ∈ T ∧ col j i ∈ T := by
    intro i j hi hju
    have h₁ := L.intersect v j u i x hv hi hx hju
    have h₂ := L.intersect v j u i y hv hi hy hju
    simp only [T, mem_insert, mem_singleton]
    unfold hits at h₁ h₂ hd
    grind only
  have hfirst : ∀ i ∈ common G v u, col v i ≠ col v z := by
    intro i hi he
    have hie := L.proper v i z (low_mem (ends hi).1).1 (low_mem (ends hz).1).1 he
    exact hzu (hie ▸ hi)
  have hused : col u x = col v z ∨ col u y = col v z := by
    have h₁ := L.intersect v u w x z hv hx hz hne.symm
    have h₂ := L.intersect v u w y z hv hy hz hne.symm
    have h₃ := hfirst x hx
    have h₄ := hfirst y hy
    unfold hits at h₁ h₂ hd
    grind only
  have out : ∀ i ∈ shared G v, col v i ∉ T →
      i ∈ common G v u ∧ col u i = col w z := by
    intro i hi hout
    obtain ⟨j, hj⟩ := shared_witness hv hi
    have he : j = u := Classical.byContradiction fun hn => hout (confined i j hj hn).1
    subst j
    refine ⟨hj, ?_⟩
    have hd₁ : col v i ≠ col w z := fun hc => hout (hc.symm ▸ (confined z w hz hne).2)
    have hd₂ : col u i ≠ col v z := by
      intro hc
      rcases hused with hx' | hy'
      · have hs := common_inj L hj hx (hc.trans hx'.symm)
        apply hout
        rw [hs]
        simp [T]
      · have hs := common_inj L hj hy (hc.trans hy'.symm)
        apply hout
        rw [hs]
        simp [T]
    have h₁ := L.intersect v u w i z hv hj hz hne.symm
    have h₂ := hfirst i hj
    unfold hits at h₁
    grind only
  have hexc : ((shared G v).filter fun i => col v i ∉ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', hi''⟩ := out i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    obtain ⟨hj', hj''⟩ := out j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    exact common_inj L hi' hj' (hi''.trans hj''.symm)
  have hfour : T.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))
  have hinter : ((shared G v).filter fun i => col v i ∈ T).card ≤ 4 := by
    refine (card_le_card_of_injOn (col v) (t := T) ?_ ?_).trans hfour
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact low_inj L ((filter_subset _ _).trans (filter_subset _ _))
  have hsum := card_filter_add_card_filter_not (s := shared G v) (fun i => col v i ∈ T)
  left
  omega

private lemma classify (L : Local G col) (hv : 7 ≤ G.degree v) : Small G v := by
  let R := fun a b : C => ∃ x u, x ∈ common G v u ∧ a = col v x ∧ b = col u x
  by_cases he : ∃ a b, R a b
  · by_cases hp : ∀ a b c d, R a b → R c d → hits a b c d
    · rcases star_or_triangle R he hp with h | h
      · obtain ⟨b, hb⟩ := h
        right; right
        exact one_second L hv b fun x u hx => hb _ _ ⟨x, u, hx, rfl, rfl⟩
      · obtain ⟨a, b, c, ht⟩ := h
        have hl : (shared G v).card ≤ ({a,b,c} : Finset C).card := by
          apply label_bound L
          intro x hx
          obtain ⟨u, hu⟩ := shared_witness hv hx
          simp only [mem_insert, mem_singleton]
          exact ht _ _ ⟨x, u, hu, rfl, rfl⟩
        left
        exact hl.trans ((card_insert_le _ _).trans ((Nat.succ_le_succ card_le_two).trans
          (by decide)))
    · have hn : ∃ a b c d, R a b ∧ R c d ∧ ¬hits a b c d := by
        by_contra h
        exact hp fun a b c d hab hcd => Classical.byContradiction fun hno =>
          h ⟨a, b, c, d, hab, hcd, hno⟩
      obtain ⟨a, b, c, d, ⟨x, u, hx, rfl, rfl⟩, ⟨y, w, hy, rfl, rfl⟩, hd⟩ := hn
      have huw : u = w := Classical.byContradiction fun hne =>
        hd (L.intersect v u w x y hv hx hy hne)
      subst w
      exact disjoint_pairs L hv hx hy hd
  · left
    have h : ¬(shared G v).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨u, hu⟩ := shared_witness hv hx
      exact he ⟨_, _, x, u, hu, rfl, rfl⟩
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    decide

private lemma sparse_loss (L : Local G col) (hv : 7 ≤ G.degree v) (hm : m G v ≤ 2) :
    (∑ x ∈ low G v, loss G x) + m G v * 60 ≤ 360 := by
  have he : ∑ x ∈ shared G v, loss G x = ∑ x ∈ low G v, loss G x := by
    apply sum_filter_of_ne
    intro x hx hn
    have h := (loss_bounds L hv hx).2.2
    rw [other_card hv hx] at h
    by_contra hsmall
    have hz : (high G x).card - 1 = 0 := by omega
    rw [hz, zero_mul] at h
    omega
  rw [← he]
  have hbase : ∀ x ∈ shared G v, loss G x ≤ 48 :=
    fun _ hx => (loss_bounds L hv (mem_filter.mp hx).1).1
  rcases classify L hv with h | ⟨h, hs⟩ | ⟨h, hs⟩
  · have hb := sum_cap hbase
    omega
  · have hb := sum_cap (s := shared G v) (f := loss G) (n := 30)
      fun x hx => (loss_bounds L hv (mem_filter.mp hx).1).2.1 (hs x hx)
    omega
  · have hb := sum_bonus (s := shared G v) (f := loss G) (a := 30) (b := 18)
        (p := fun x => 2 < (high G x).card) (by
      intro x hx
      split
      · exact hbase x hx
      · exact (loss_bounds L hv (mem_filter.mp hx).1).2.1 (by omega))
    omega

/-- The global discharging conclusion under the local graph hypotheses. -/
theorem edge_bound (L : Local G col) : G.edgeFinset.card ≤ 3 * Fintype.card V := by
  apply handshake
  intro v hv
  by_cases hm : 3 ≤ m G v
  · exact dense_loss L hv hm
  · exact sparse_loss L hv (by omega)

#print axioms edge_bound

end Rainbow6.Charge

