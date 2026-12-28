import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Definitions

A finite directed multigraph has a finite type `V` of vertices, a finite type `A` of arcs, and two maps
`tail head : A → V`. Parallel arcs are allowed. A spanning subdigraph is a set `F` of arcs.

`D` is *rooted `(k,l)`-connected* with root `r` if for every nonempty set `S` of vertices without `r` and
every set `W` of fewer than `k` vertices, disjoint from `S` and without `r`, at least `l(k-|W|)` arcs have
their head in `S` and their tail outside `S ∪ W`. For `k = 1` this is the condition in Edmonds' disjoint
arborescences theorem. *Rooted `k`-connected* is the case `l = 1`.
-/

open Finset

namespace DirectedPacking

variable {V A : Type*} [DecidableEq V]

/-- The arcs of `F` that enter `S` from outside `S ∪ W`. -/
def enter (tail head : A → V) (F : Finset A) (S W : Finset V) : Finset A :=
  {a ∈ F | head a ∈ S ∧ tail a ∉ S ∧ tail a ∉ W}

/-- The spanning subdigraph with arc set `F` is rooted `(k,l)`-connected with root `r`. -/
def RootedConnected (tail head : A → V) (F : Finset A) (r : V) (k l : ℕ) : Prop :=
  ∀ S W : Finset V, S.Nonempty → r ∉ S → r ∉ W → Disjoint S W → W.card < k →
    l * (k - W.card) ≤ (enter tail head F S W).card

/-- The digraph contains `l` pairwise arc-disjoint spanning subdigraphs which are all rooted
`k`-connected. -/
def Splits (tail head : A → V) (r : V) (k l : ℕ) : Prop :=
  ∃ F : Fin l → Finset A, (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    ∀ i, RootedConnected tail head (F i) r k 1

/-- The list `p` of arcs is a directed walk from the first vertex to the second. -/
def IsWalk (tail head : A → V) : V → List A → V → Prop
  | u, [], w => u = w
  | u, a :: p, w => tail a = u ∧ IsWalk tail head (head a) p w

/-- In the spanning subdigraph with arc set `F` there are, for every `v ≠ r`, `k` directed walks from `r`
to `v` such that no two of them have a common arc or a common inner vertex. -/
def OpenlyDisjointPaths (tail head : A → V) (F : Finset A) (r : V) (k : ℕ) : Prop :=
  ∀ v, v ≠ r → ∃ P : Fin k → List A, (∀ i, (∀ a ∈ P i, a ∈ F) ∧ IsWalk tail head r (P i) v) ∧
    ∀ i j, i ≠ j → List.Disjoint (P i) (P j) ∧
      ∀ a ∈ P i, ∀ b ∈ P j, head a = head b → head a = v

/-! ### Counting arcs by their two ends -/

/-- The number of arcs of `F` from `t` to `v`. -/
def mult [DecidableEq A] (tail head : A → V) (F : Finset A) (t v : V) : ℕ :=
  ({a ∈ F | tail a = t ∧ head a = v} : Finset A).card

variable [DecidableEq A]

/-! ### Openly disjoint paths -/

omit [DecidableEq V] [DecidableEq A] in
/-- A directed walk that starts outside `S` and ends in `S` has an arc entering `S`; the tail of that arc
is the start of the walk or the head of another arc of the walk. -/
lemma IsWalk.exists_enter {tail head : A → V} {S : Finset V} {v : V} (hv : v ∈ S) :
    ∀ (p : List A) (u : V), IsWalk tail head u p v → u ∉ S →
      ∃ a ∈ p, head a ∈ S ∧ tail a ∉ S ∧ (tail a = u ∨ ∃ b ∈ p, head b = tail a)
  | [], u, h, hu => absurd (h ▸ hv) hu
  | a :: p, u, h, hu => by
    obtain ⟨h1, h2⟩ := h
    by_cases ha : head a ∈ S
    · exact ⟨a, by simp, ha, h1 ▸ hu, .inl h1⟩
    · obtain ⟨b, hb, hb1, hb2, hb3⟩ := IsWalk.exists_enter hv p (head a) h2 ha
      refine ⟨b, by simp [hb], hb1, hb2, .inr ?_⟩
      rcases hb3 with h3 | ⟨c, hc, h3⟩
      · exact ⟨a, by simp, h3.symm⟩
      · exact ⟨c, by simp [hc], h3⟩

omit [DecidableEq A] in
/-- `k` openly disjoint directed paths from the root to every other vertex imply rooted
`k`-connectivity (the easy direction of Menger's theorem). -/
lemma OpenlyDisjointPaths.rootedConnected {tail head : A → V} {F : Finset A} {r : V} {k : ℕ}
    (h : OpenlyDisjointPaths tail head F r k) : RootedConnected tail head F r k 1 := by
  classical
  intro S W ⟨v, hv⟩ hrS hrW hSW _
  obtain ⟨P, hP, hdis⟩ := h v (fun e => hrS (e ▸ hv))
  choose f hfP hfS hfS' hft using fun i => (hP i).2.exists_enter hv (P i) r hrS
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j hij; by_contra hne
    exact (hdis i j hne).1 (hfP i) (hij ▸ hfP j)
  -- at most `|W|` of the chosen arcs have their tail in `W`
  have hbad : ({i | tail (f i) ∈ W} : Finset (Fin k)).card ≤ W.card := by
    apply card_le_card_of_injOn (fun i => tail (f i))
    · intro i hi; simpa using hi
    · intro i hi j hj hij
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      by_contra hne
      rcases hft i with h1 | ⟨a, ha, h1⟩
      · exact hrW (h1 ▸ hi)
      rcases hft j with h2 | ⟨b, hb, h2⟩
      · exact hrW (h2 ▸ hj)
      have h3 := (hdis i j hne).2 a ha b hb (by rw [h1, h2]; exact hij)
      rw [h1] at h3
      exact disjoint_left.1 hSW (h3 ▸ hv) (h3 ▸ hi)
  have hgood : ({i | tail (f i) ∉ W} : Finset (Fin k)).card ≤ (enter tail head F S W).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [enter, coe_filter, Set.mem_ofPred_eq]
      exact ⟨(hP i).1 _ (hfP i), hfS i, hfS' i, hi⟩
    · intro i _ j _ hij; exact hinj i j hij
  have hall := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => tail (f i) ∈ W)
  rw [card_univ, Fintype.card_fin] at hall
  omega

variable [Fintype V]

lemma card_enter (tail head : A → V) (F : Finset A) (S W : Finset V) :
    (enter tail head F S W).card = ∑ t ∈ (S ∪ W)ᶜ, ∑ v ∈ S, mult tail head F t v := by
  rw [← sum_product']
  rw [card_eq_sum_card_fiberwise (f := fun a => (tail a, head a)) (t := (S ∪ W)ᶜ ×ˢ S)]
  · refine sum_congr rfl ?_
    rintro ⟨t, v⟩ h
    simp only [mem_product, mem_compl, mem_union, not_or] at h
    unfold mult enter
    congr 1
    ext a
    simp only [mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, rfl, rfl⟩; exact ⟨⟨h1, h.2, h.1.1, h.1.2⟩, rfl, rfl⟩
  · intro a ha
    simp only [enter, coe_filter, Set.mem_ofPred_eq] at ha
    simp [ha.2.1, ha.2.2.1, ha.2.2.2]

/-- **Sufficient condition.** Count the arcs from `r` into `S` in full, and from every other tail outside
`S` at most `l` arcs. If this always gives at least `kl`, the digraph is rooted `(k,l)`-connected. -/
lemma rootedConnected_of_capped (tail head : A → V) (F : Finset A) (r : V) (k l : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → r ∉ S →
      k * l ≤ ∑ v ∈ S, mult tail head F r v +
        ∑ t ∈ Sᶜ.erase r, min l (∑ v ∈ S, mult tail head F t v)) :
    RootedConnected tail head F r k l := by
  intro S W hS hrS hrW hSW hW
  rw [card_enter]
  have h1 := h S hS hrS
  have hsplit : Sᶜ.erase r = (S ∪ W)ᶜ.erase r ∪ W := by
    ext x
    simp only [mem_erase, mem_compl, mem_union, not_or]
    constructor
    · rintro ⟨hx, hx'⟩; by_cases hw : x ∈ W <;> simp_all
    · rintro (⟨h1, h2, _⟩ | hx)
      · exact ⟨h1, h2⟩
      · exact ⟨fun e => hrW (e ▸ hx), fun hs => (disjoint_left.1 hSW hs hx)⟩
  have hdis : Disjoint ((S ∪ W)ᶜ.erase r) W := by
    rw [disjoint_left]; intro x hx hw
    simp only [mem_erase, mem_compl, mem_union, not_or] at hx
    exact hx.2.2 hw
  rw [hsplit, sum_union hdis] at h1
  have h2 : ∑ t ∈ W, min l (∑ v ∈ S, mult tail head F t v) ≤ W.card * l := by
    simpa using sum_le_card_nsmul W _ l (fun t _ => min_le_left _ _)
  have h3 : ∑ t ∈ (S ∪ W)ᶜ.erase r, min l (∑ v ∈ S, mult tail head F t v)
      ≤ ∑ t ∈ (S ∪ W)ᶜ.erase r, ∑ v ∈ S, mult tail head F t v :=
    sum_le_sum fun t _ => min_le_right _ _
  have hr : r ∈ (S ∪ W)ᶜ := by simp [hrS, hrW]
  rw [← add_sum_erase _ _ hr]
  have h4 : l * (k - W.card) + W.card * l = k * l := by
    rw [mul_comm l, ← add_mul]; congr 1; omega
  omega

/-- **Necessary condition.** In a rooted `k`-connected digraph every nonempty `S` without `r` that gets no
arc from `r` has at least `k` different in-neighbours. -/
lemma RootedConnected.card_inNeighbours {tail head : A → V} {F : Finset A} {r : V} {k : ℕ}
    (h : RootedConnected tail head F r k 1) (S : Finset V) (hS : S.Nonempty) (hrS : r ∉ S)
    (h0 : ∀ v ∈ S, mult tail head F r v = 0) :
    k ≤ ({t ∈ Sᶜ | ∃ v ∈ S, 0 < mult tail head F t v} : Finset V).card := by
  by_contra hlt
  push Not at hlt
  set W : Finset V := {t ∈ Sᶜ | ∃ v ∈ S, 0 < mult tail head F t v} with hWdef
  have hrW : r ∉ W := by
    rw [hWdef, mem_filter]; rintro ⟨_, v, hv, hpos⟩; have := h0 v hv; omega
  have hSW : Disjoint S W := by
    rw [disjoint_left]; intro x hx hw
    rw [hWdef, mem_filter, mem_compl] at hw; exact hw.1 hx
  have h1 := h S W hS hrS hrW hSW hlt
  rw [card_enter] at h1
  have h2 : ∑ t ∈ (S ∪ W)ᶜ, ∑ v ∈ S, mult tail head F t v = 0 := by
    refine sum_eq_zero fun t ht => sum_eq_zero fun v hv => ?_
    simp only [mem_compl, mem_union, not_or] at ht
    by_contra hne
    exact ht.2 (by rw [hWdef, mem_filter, mem_compl]; exact ⟨ht.1, v, hv, Nat.pos_of_ne_zero hne⟩)
  omega

end DirectedPacking
