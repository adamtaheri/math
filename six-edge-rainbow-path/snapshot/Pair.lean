import Base

/-!
# Two high vertices with a common low neighbor

The first part proves the counting argument using the two injective color lists
and the restriction on extra colors. The second part derives that restriction
from rainbow paths, then applies the counting argument.
-/
namespace Rainbow6.Charge
namespace Pair

open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- D is the fan at the second high vertex, excluding the first. L and D ∩ T are
the common neighbors of low and non-low degree. X lists the extra colors. -/
structure Fans (V C : Type*) where
  D : Finset V
  L : Finset V
  T : Finset V
  f : V → C
  g : V → C
  X : V → Finset C
  d : V → ℕ
  many : 6 ≤ D.card
  inc : L ⊆ D
  sep : ∀ p ∈ L, p ∉ T
  left : Set.InjOn f (↑L : Set V)
  right : Set.InjOn g (↑D : Set V)
  enough : ∀ p ∈ D, 2 ≤ (X p).card
  size : ∀ p ∈ D, d p ≤ (X p).card + 2
  large : ∀ p ∈ D, p ∉ L → p ∉ T → 3 ≤ (X p).card
  top : ∀ p ∈ T, 4 ≤ (X p).card

/-- The restriction is monotone in F. We will use a three-element subset
of F to exclude every cardinality above two at once. -/
structure Rule (P : Fans V C) (F : Finset C) : Prop where
  miss : ∀ x ∈ P.L, P.f x ∉ F
  extra : ∀ x ∈ P.L, ∀ p ∈ P.D, x ≠ p → P.g p ≠ P.f x →
    ∀ c ∈ F, c ≠ P.g x → c ≠ P.g p → (p ∈ P.T → c ≠ P.f p) →
    P.X p ⊆ {P.f x, P.g x, c}

variable {P : Fans V C} {F : Finset C} {x p : V}

lemma erase_le_add {α : Type*} [DecidableEq α] (S : Finset α) (a : α) :
    S.card ≤ (S.erase a).card + 1 := by
  by_cases h : a ∈ S
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

omit [DecidableEq V] in
lemma Rule.mono (H : Rule P F) {K : Finset C} (hk : K ⊆ F) : Rule P K where
  miss x hx h := H.miss x hx (hk h)
  extra x hx p hp hne hcol c hc := H.extra x hx p hp hne hcol c (hk hc)

/-- Two available colors leave only the two colors of the initial spoke.
The same argument excludes the two classes outside L. -/
lemma Rule.two (H : Rule P F) (hx : x ∈ P.L) (hp : p ∈ P.D)
    (hne : x ≠ p) (hcol : P.g p ≠ P.f x) {S : Finset C}
    (hs : S ⊆ F) (hX : P.g x ∉ S) (hP : P.g p ∉ S) (hsz : 2 ≤ S.card) :
    p ∈ P.L ∧ P.d p ≤ 4 ∧ (P.X p).card = 2 ∧ P.f x ∈ P.X p := by
  have hnt : p ∉ P.T := by
    intro ht
    have h := erase_le_add S (P.f p)
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (S.erase (P.f p)).card by omega)
    obtain ⟨hne', hc'⟩ := mem_erase.mp hc
    have hsub := H.extra x hx p hp hne hcol c (hs hc')
      (fun e => hX (e ▸ hc')) (fun e => hP (e ▸ hc')) (fun _ => hne')
    have hle : (P.X p).card ≤ 3 := (card_le_card hsub).trans card_le_three
    have := P.top p ht
    omega
  have sub (c : C) (hc : c ∈ S) : P.X p ⊆ {P.f x, P.g x, c} :=
    H.extra x hx p hp hne hcol c (hs hc)
      (fun e => hX (e ▸ hc)) (fun e => hP (e ▸ hc)) (fun ht => (hnt ht).elim)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hsz
  have hsub : P.X p ⊆ {P.f x, P.g x} := by
    intro t ht
    have za := sub a ha ht
    have zb := sub b hb ht
    simp only [mem_insert, mem_singleton] at za zb ⊢
    grind
  have hle : (P.X p).card ≤ 2 := (card_le_card hsub).trans card_le_two
  have hge := P.enough p hp
  have he : P.X p = {P.f x, P.g x} :=
    eq_of_subset_of_card_le hsub (card_le_two.trans hge)
  have hl : p ∈ P.L := by
    by_contra hn
    have := P.large p hp hn hnt
    omega
  have hd := P.size p hp
  exact ⟨hl, by omega, by omega, he.symm ▸ mem_insert_self _ _⟩

/-- The g-colors outside F account for all but at most |F| entries of D. -/
def free (P : Fans V C) (F : Finset C) := P.D.filter fun x => P.g x ∉ F

omit [DecidableEq V] in
lemma free_size (P : Fans V C) (F : Finset C) : 6 ≤ (free P F).card + F.card := by
  have hsub : P.D.image P.g ⊆ (free P F).image P.g ∪ F := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    by_cases h : P.g x ∈ F
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx, h⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injOn P.right] at h
  exact P.many.trans (h.trans (Nat.add_le_add_right card_image_le _))

omit [DecidableEq V] in
lemma free_D (hp : p ∈ free P F) : p ∈ P.D := (mem_filter.mp hp).1
omit [DecidableEq V] in
lemma free_not (hp : p ∈ free P F) : P.g p ∉ F := (mem_filter.mp hp).2


/-- Once one entry of L lies in the free part, the whole free part lies
in L. A hypothetical outside entry would identify all the remaining
free g-colors' vertices as the same vertex. -/
lemma Rule.free_low (H : Rule P F) (ha : 2 ≤ F.card) (hs : 3 ≤ (free P F).card)
    (hx : x ∈ P.L) (hfx : x ∈ free P F) : free P F ⊆ P.L := by
  have lock {z q : V} (hz : z ∈ P.L) (hfz : z ∈ free P F) (hq : q ∈ free P F)
      (hn : q ∉ P.L) : P.g q = P.f z := by
    by_contra h
    have hne : z ≠ q := fun e => hn (e ▸ hz)
    exact hn (H.two hz (free_D hq) hne h (Subset.refl F) (free_not hfz) (free_not hq) ha).1
  intro p hp
  by_contra hn
  have equal : P.g p = P.f x := lock hx hfx hp hn
  have small : ((free P F).erase p).card ≤ 1 := by
    apply card_le_one.mpr
    have e {z : V} (hz : z ∈ (free P F).erase p) : z = x := by
      obtain ⟨hne, hfz⟩ := mem_erase.mp hz
      have hl : z ∈ P.L := by
        by_contra hnz
        exact hne (P.right (free_D hfz) (free_D hp) ((lock hx hfx hfz hnz).trans equal.symm))
      exact P.left hl hx ((lock hl hfz hp hn).symm.trans equal)
    intro y hy z hz
    exact (e hy).trans (e hz).symm
  have := erase_le_add (free P F) p
  omega

/-- Each free p has at least one eligible free witness. Apart from p and
a possible ineligible witness, all of the distinct f-colors must occur
among its two extra colors. -/
lemma Rule.free_four (H : Rule P F) (ha : 2 ≤ F.card) (hs : 3 ≤ (free P F).card)
    (hl : free P F ⊆ P.L) :
    (free P F).card ≤ 4 ∧ ∀ p ∈ free P F, P.d p ≤ 4 := by
  have bound (p : V) (hp : p ∈ free P F) : (free P F).card ≤ 4 ∧ P.d p ≤ 4 := by
    have inj : Set.InjOn P.f (↑(free P F) : Set V) :=
      fun _ hx _ hy => P.left (hl hx) (hl hy)
    have hc := card_image_of_injOn inj
    have lt : ({P.f p, P.g p} : Finset C).card < ((free P F).image P.f).card :=
      card_le_two.trans_lt (by omega)
    obtain ⟨a, ha', na⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha'
    have hne : x ≠ p := by
      rintro rfl
      exact na (mem_insert_self _ _)
    have hcol : P.g p ≠ P.f x := fun h => na (by simp [h])
    obtain ⟨_, hd, he, _⟩ := H.two (hl hx) (free_D hp) hne hcol (Subset.refl F)
      (free_not hx) (free_not hp) ha
    have sub : (free P F).image P.f ⊆ insert (P.f p) (insert (P.g p) (P.X p)) := by
      apply image_subset_iff.mpr
      intro y hy
      by_cases h : y = p
      · exact mem_insert.mpr (Or.inl (congrArg P.f h))
      by_cases g : P.g p = P.f y
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl g.symm)))
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
        (H.two (hl hy) (free_D hp) h g (Subset.refl F) (free_not hy) (free_not hp) ha).2.2.2)))
    have h₁ := card_le_card sub
    have h₂ := card_insert_le (P.f p) (insert (P.g p) (P.X p))
    have h₃ := card_insert_le (P.g p) (P.X p)
    exact ⟨by omega, hd⟩
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (free P F).card by omega)
  exact ⟨(bound p hp).1, fun q hq => (bound q hq).2⟩

/-- Exclude a three-element color set. -/
lemma Rule.no_three (H : Rule P F) (hn : P.L.Nonempty) (ha : F.card = 3) : False := by
  have hs : 3 ≤ (free P F).card := by
    have := free_size P F
    omega
  obtain ⟨y, hy⟩ := hn
  have hex : ∃ x ∈ P.L, x ∈ free P F := by
    have big := erase_le_add F (P.g y)
    obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp (show 1 < (free P F).card by omega)
    have pick : ∃ z ∈ free P F, P.g z ≠ P.f y := by
      by_cases h : P.g p = P.f y
      · exact ⟨q, hq, fun e => hne (P.right (free_D hp) (free_D hq) (h.trans e.symm))⟩
      · exact ⟨p, hp, h⟩
    obtain ⟨z, hz, hg⟩ := pick
    by_cases h : y = z
    · exact ⟨z, h ▸ hy, hz⟩
    have he := H.two hy (free_D hz) h hg (erase_subset (P.g y) F) (notMem_erase _ _)
      (fun e => free_not hz (mem_erase.mp e).2) (by omega)
    exact ⟨z, he.1, hz⟩
  obtain ⟨x, hx, hfx⟩ := hex
  have hl := H.free_low (by omega) hs hx hfx
  have sub : P.D ⊆ free P F := by
    intro p hp
    apply mem_filter.mpr
    refine ⟨hp, ?_⟩
    intro hg
    have hforce (z : V) (hz : z ∈ free P F) :
        (P.X p).card = 2 ∧ P.f z ∈ P.X p := by
      have hzp : z ≠ p := by
        rintro rfl
        exact free_not hz hg
      have hncol : P.g p ≠ P.f z := fun h => H.miss z (hl hz) (h ▸ hg)
      exact (H.two (hl hz) hp hzp hncol (erase_subset (P.g p) F)
        (fun he => free_not hz (mem_erase.mp he).2) (notMem_erase _ _)
        (by have := erase_le_add F (P.g p); omega)).2.2
    have hle : (free P F).card ≤ (P.X p).card :=
      card_le_card_of_injOn P.f (fun z hz => (hforce z hz).2)
        (fun _ h₁ _ h₂ => P.left (hl h₁) (hl h₂))
    have he := (hforce x hfx).1
    omega
  have hle := (H.free_four (by omega) hs hl).1
  have hge := P.many.trans (card_le_card sub)
  omega


omit [DecidableEq V] in
/-- When both g-colors on L are taken from F, no two vertices of L
can coexist. Pick a free endpoint whose color misses every f-color on L. -/
lemma Rule.none_free (H : Rule P F) (ha : F.card = 2)
    (h : ∀ x ∈ P.L, P.g x ∈ F) : P.L.card ≤ 1 := by
  by_contra! hsmall
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hsmall
  have hs := free_size P F
  have hl : P.L.card ≤ F.card := card_le_card_of_injOn P.g (fun z hz => h z hz)
    (fun _ h₁ _ h₂ => P.right (P.inc h₁) (P.inc h₂))
  have lt : (P.L.image P.f).card < ((free P F).image P.g).card := by
    rw [card_image_of_injOn P.left, card_image_of_injOn
      (show Set.InjOn P.g (↑(free P F) : Set V) from
        fun _ h₁ _ h₂ => P.right (free_D h₁) (free_D h₂))]
    omega
  obtain ⟨a, ha', hna⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha'
  have hnl : p ∉ P.L := fun e => free_not hp (h p e)
  have drop (z : V) (hz : z ∈ P.L) (c : C) (hc : c ∈ F)
      (hne' : c ≠ P.g z) (ht : p ∈ P.T → c ≠ P.f p) :
      P.X p ⊆ {P.f z, P.g z, c} :=
    H.extra z hz p (free_D hp) (fun e => hnl (e ▸ hz))
      (fun e => hna (mem_image.mpr ⟨z, hz, e.symm⟩)) c hc hne'
      (fun e => free_not hp (e ▸ hc)) ht
  have notT : p ∉ P.T := by
    intro ht
    have hbig := P.top p ht
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (F.erase (P.f p)).card by
      have := erase_le_add F (P.f p)
      omega)
    obtain ⟨hne', hc'⟩ := mem_erase.mp hc
    have pick : ∃ z ∈ P.L, c ≠ P.g z := by
      by_cases hcx : c = P.g x
      · exact ⟨y, hy, fun e => hne (P.right (P.inc hx) (P.inc hy) (hcx.symm.trans e))⟩
      · exact ⟨x, hx, hcx⟩
    obtain ⟨z, hz, hcz⟩ := pick
    have hle : (P.X p).card ≤ 3 :=
      (card_le_card (drop z hz c hc' hcz (fun _ => hne'))).trans card_le_three
    omega
  have hbig := P.large p (free_D hp) hnl notT
  obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (P.X p).card by omega)
  have eq (z : V) (hz : z ∈ P.L) : t = P.f z := by
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (F.erase (P.g z)).card by
      have := erase_le_add F (P.g z)
      omega)
    obtain ⟨hne', hc'⟩ := mem_erase.mp hc
    have hmem := drop z hz c hc' hne' (fun e => (notT e).elim) ht
    rcases mem_insert.mp hmem with h₁ | h₁
    · exact h₁
    rcases mem_insert.mp h₁ with h₂ | h₂
    · exact (hnt (h₂.symm ▸ h z hz)).elim
    exact (hnt ((mem_singleton.mp h₂).symm ▸ hc')).elim
  exact hne (P.left hx hy ((eq x hx).symm.trans (eq y hy)))

/-- If at least one common low entry is free, every common low entry
must be free. Otherwise one extra color would cover at least four
entries via two injective lists. -/
lemma Rule.all_free (H : Rule P F) (ha : F.card = 2)
    (hs : 4 ≤ (free P F).card) (hl : free P F ⊆ P.L) : P.L ⊆ free P F := by
  intro p hp
  apply mem_filter.mpr
  refine ⟨P.inc hp, ?_⟩
  intro hg
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (F.erase (P.g p)).card by
    have := erase_le_add F (P.g p)
    omega)
  obtain ⟨hne', hc'⟩ := mem_erase.mp hc
  obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c} : Finset C).card < (P.X p).card by
      rw [card_singleton]
      exact P.enough p (P.inc hp))
  have dich (z : V) (hz : z ∈ free P F) : P.f z = t ∨ P.g z = t := by
    have hzp : z ≠ p := by
      rintro rfl
      exact free_not hz hg
    have hsub := H.extra z (hl hz) p (P.inc hp) hzp
      (fun h => H.miss z (hl hz) (h ▸ hg)) c hc'
      (fun h => free_not hz (h ▸ hc')) hne' (fun h => (P.sep p hp h).elim)
    rcases mem_insert.mp (hsub ht) with h | h
    · exact .inl h.symm
    rcases mem_insert.mp h with h' | h'
    · exact .inr h'.symm
    exact (hnt h').elim
  let s := (free P F).filter (fun z => P.f z = t)
  let r := (free P F).filter (fun z => P.g z = t)
  have hsub : free P F ⊆ s ∪ r := by
    intro z hz
    apply mem_union.mpr
    rcases dich z hz with h | h
    · exact .inl (mem_filter.mpr ⟨hz, h⟩)
    · exact .inr (mem_filter.mpr ⟨hz, h⟩)
  have hs₁ : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, ei⟩ := mem_filter.mp hi
    obtain ⟨hj, ej⟩ := mem_filter.mp hj
    exact P.left (hl hi) (hl hj) (ei.trans ej.symm)
  have hs₂ : r.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, ei⟩ := mem_filter.mp hi
    obtain ⟨hj, ej⟩ := mem_filter.mp hj
    exact P.right (free_D hi) (free_D hj) (ei.trans ej.symm)
  have hle := (card_le_card hsub).trans (card_union_le s r)
  omega

lemma Rule.bounds (H : Rule P F) (hn : P.L.Nonempty) :
    F.card ≤ 2 ∧ (F.card = 2 →
      P.L.card ≤ 4 ∧ (P.L.filter (fun x => P.d x = 5)).card ≤ 1) := by
  constructor
  · by_contra! h
    obtain ⟨K, hk, hsz⟩ := exists_subset_card_eq (show 3 ≤ F.card by omega)
    exact (H.mono hk).no_three hn hsz
  intro ha
  by_cases h : ∀ x ∈ P.L, P.g x ∈ F
  · have hle := H.none_free ha h
    exact ⟨by omega, (card_filter_le _ _).trans hle⟩
  push Not at h
  obtain ⟨x, hx, hg⟩ := h
  have hs : 4 ≤ (free P F).card := by
    have := free_size P F
    omega
  have hl := H.free_low (by omega) (by omega) hx (mem_filter.mpr ⟨P.inc hx, hg⟩)
  have hf := H.all_free ha hs hl
  obtain ⟨hsz, hd⟩ := H.free_four (by omega) (by omega) hl
  refine ⟨(card_le_card hf).trans hsz, ?_⟩
  apply card_le_one.mpr
  intro p hp q _
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  have := hd p (hf hp)
  omega


section Graph

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
variable {u v y q a b : V}

omit [DecidableEq C] in
/-- Prepending a vertex of degree at least six with a fresh color contradicts C.
By B that vertex cannot already be the terminal vertex of the arm. -/
private lemma prepend (H : Restrictions G col) (hv : 7 ≤ G.degree v)
    (hy : G.Adj v y) (hdy : 6 ≤ G.degree y)
    (hxy : y ≠ x) (hay : y ≠ a) (hby : y ≠ b)
    (h : Rainbow G col [v,x,a,b,q])
    (h₁ : col v y ≠ col v x) (h₂ : col v y ≠ col x a)
    (h₃ : col v y ≠ col a b) (h₄ : col v y ≠ col b q) : False := by
  have hdq := H.B v x a b q hv h
  have hqy : y ≠ q := by
    rintro rfl
    omega
  have hr : Rainbow G col [y,v,x,a,b,q] := by
    simp [Rainbow] at h ⊢
    rw [H.symm y v hy.symm]
    exact ⟨⟨⟨hy.symm.ne, hxy, hay, hby, hqy⟩, h.1⟩,
      ⟨hy.symm, h.2.1⟩, ⟨h₁, h₂, h₃, h₄⟩, h.2.2⟩
  have := H.C' y v x a b q hv hr
  omega

/-- Delete three possible vertices and exclude three colors at u. The
edge to the predecessor is already deleted, including its color. -/
private lemma fresh (H : Restrictions G col) (hu : 7 ≤ G.degree u)
    (v x p : V) (i j k : C) :
    ∃ q, G.Adj u q ∧ q ≠ v ∧ q ≠ x ∧ q ≠ p ∧
      col u q ≠ i ∧ col u q ≠ j ∧ col u q ≠ k := by
  let W := (((G.neighborFinset u).erase v).erase x).erase p
  have hbig : 4 ≤ W.card := by
    have h₁ := erase_le_add (G.neighborFinset u) v
    have h₂ := erase_le_add ((G.neighborFinset u).erase v) x
    have h₃ := erase_le_add (((G.neighborFinset u).erase v).erase x) p
    rw [G.card_neighborFinset_eq_degree] at h₁
    unfold W
    omega
  have adj {q : V} (hq : q ∈ W) : G.Adj u q :=
    (G.mem_neighborFinset u q).mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hq).2).2).2
  have inj : Set.InjOn (col u) (↑W : Set V) :=
    fun q hq r hr => H.proper u q r (adj hq) (adj hr)
  have lt : ({i, j, k} : Finset C).card < (W.image (col u)).card := by
    rw [card_image_of_injOn inj]
    exact card_le_three.trans_lt hbig
  obtain ⟨c, hc, hn⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
  have h := adj hq
  simp only [W, mem_erase] at hq
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact ⟨q, h, hq.2.2.1, hq.2.1, hq.1, hn⟩

/-- Fix a surviving color at v, represented by the neighbor y. An extra
edge at p of a fourth color either completes the direct arm or, if it
returns to x, gives a rerouted arm with a freely chosen last edge. -/
private lemma edge_restriction (H : Restrictions G col)
    (hv : 7 ≤ G.degree v) (hu : 7 ≤ G.degree u) (hvu : v ≠ u)
    (hvx : G.Adj v x) (hux : G.Adj u x) (hdx : G.degree x ≤ 5)
    (hup : G.Adj u p) (hpv : p ≠ v) (hxp : x ≠ p)
    (helig : col u p ≠ col v x)
    (hy : G.Adj v y) (hdy : 6 ≤ G.degree y) (hyu : y ≠ u) (hyp : y ≠ p)
    (hyx' : col v y ≠ col u x) (hyp' : col v y ≠ col u p)
    (hpq : G.Adj p q) (hqu : q ≠ u) (hqv : q ≠ v) :
    col p q ∈ ({col v x, col u x, col v y} : Finset C) := by
  by_contra hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  have hyx : y ≠ x := by
    rintro rfl
    omega
  have diff : col v y ≠ col v x := fun e => hyx (H.proper v y x hy hvx e)
  by_cases hq : q = x
  · subst q
    obtain ⟨r, hur, hrv, hrx, hrp, hri, hrj, hrk⟩ :=
      fresh H hu v x p (col v x) (col p x) (col v y)
    have hpx : col p x ≠ col u p := by
      rw [H.symm u p hup]
      exact fun e => hux.symm.ne (H.proper p x u hpq hup.symm e)
    have hpr : col u p ≠ col u r := fun e => hrp.symm (H.proper u p r hup hur e)
    have arm : Rainbow G col [v,x,p,u,r] := by
      simp [Rainbow]
      rw [H.symm x p hpq.symm, H.symm p u hup.symm]
      exact ⟨⟨⟨hvx.ne, hpv.symm, hvu, hrv.symm⟩, ⟨hxp, hux.symm.ne, hrx.symm⟩,
          ⟨hup.symm.ne, hrp.symm⟩, hur.ne⟩,
        ⟨hvx, hpq.symm, hup.symm, hur⟩,
        ⟨(Ne.symm hn.1), helig.symm, hri.symm⟩, ⟨hpx, hrj.symm⟩, hpr⟩
    exact prepend H hv hy hdy hyx hyp hyu arm diff
      ((H.symm x p hpq.symm).symm ▸ (Ne.symm hn.2.2))
      ((H.symm p u hup.symm).symm ▸ hyp') hrk.symm
  · have hxu : col v x ≠ col u x := by
      rw [H.symm v x hvx, H.symm u x hux]
      exact fun e => hvu (H.proper x v u hvx.symm hux.symm e)
    have hxp' : col u x ≠ col u p := fun e => hxp (H.proper u x p hux hup e)
    have hlast : col u p ≠ col p q := by
      rw [H.symm u p hup]
      exact fun e => hqu.symm (H.proper p u q hup.symm hpq e)
    have arm : Rainbow G col [v,x,u,p,q] := by
      simp [Rainbow]
      rw [H.symm x u hux.symm]
      exact ⟨⟨⟨hvx.ne, hvu, hpv.symm, hqv.symm⟩, ⟨hux.symm.ne, hxp, (Ne.symm hq)⟩,
          ⟨hup.ne, hqu.symm⟩, hpq.ne⟩,
        ⟨hvx, hux.symm, hup, hpq⟩,
        ⟨hxu, helig.symm, (Ne.symm hn.1)⟩, ⟨hxp', (Ne.symm hn.2.1)⟩, hlast⟩
    exact prepend H hv hy hdy hyx hyu hyp arm diff
      ((H.symm x u hux.symm).symm ▸ hyx') hyp' (Ne.symm hn.2.2)


private def core (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  ((G.neighborFinset v).filter fun y => ¬ G.degree y ≤ 5).erase u

private lemma core_spec (hy : y ∈ core G v u) :
    y ≠ u ∧ G.Adj v y ∧ 6 ≤ G.degree y := by
  change y ≠ u ∧ G.Adj v y ∧ 5 < G.degree y
  simpa [core] using hy

private lemma common_spec (hx : x ∈ common G v u) :
    (G.Adj v x ∧ G.degree x ≤ 5) ∧ u ≠ v ∧ G.Adj x u ∧ 7 ≤ G.degree u := by
  simpa [common, low, others, high] using hx

/-- Realize the counting hypotheses with the two neighbor lists.
We take T to be the whole core at v, as only its intersection with D
is tested by the restriction. -/
private lemma count_at_pair (H : Restrictions G col)
    (hv : 7 ≤ G.degree v) (hn : (common G v u).Nonempty) :
    (core G v u).card ≤ 2 ∧ ((core G v u).card = 2 →
      (common G v u).card ≤ 4 ∧
      ((common G v u).filter fun x => G.degree x = 5).card ≤ 1) := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨_, huv, _, hu⟩ := common_spec hr
  let D := (G.neighborFinset u).erase v
  let Z (p : V) := ((G.neighborFinset p).erase u).erase v
  let X (p : V) := (Z p).image (col p)
  let F := (core G v u).image (col v)
  have dp {p : V} (hp : p ∈ D) : p ≠ v ∧ G.Adj u p := by
    simpa [D] using hp
  have zq {p q : V} (hq : q ∈ Z p) : q ≠ v ∧ q ≠ u ∧ G.Adj p q := by
    simpa [Z] using hq
  have eqZ (p : V) : (X p).card = (Z p).card :=
    card_image_of_injOn (fun q hq t ht => H.proper p q t (zq hq).2.2 (zq ht).2.2)
  have zsize (p : V) : G.degree p ≤ (X p).card + 2 := by
    rw [eqZ]
    have h₁ := erase_le_add (G.neighborFinset p) u
    have h₂ := erase_le_add ((G.neighborFinset p).erase u) v
    rw [G.card_neighborFinset_eq_degree] at h₁
    unfold Z
    omega
  have sub : common G v u ⊆ D := by
    intro x hx
    obtain ⟨⟨hxv, _⟩, _, hxu, _⟩ := common_spec hx
    exact mem_erase.mpr ⟨hxv.symm.ne, (G.mem_neighborFinset u x).mpr hxu.symm⟩
  have hlarge (p : V) (hp : p ∈ D) (hnl : p ∉ common G v u) (hnt : p ∉ core G v u) :
      3 ≤ (X p).card := by
    have hno : ¬ G.Adj p v := by
      intro hpv
      by_cases hl : G.degree p ≤ 5
      · apply hnl
        simp only [common, low, others, high, mem_filter, mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨hpv.symm, hl⟩, huv, (dp hp).2.symm, hu⟩
      · apply hnt
        exact mem_erase.mpr ⟨(dp hp).2.symm.ne, mem_filter.mpr
          ⟨(G.mem_neighborFinset v p).mpr hpv.symm, hl⟩⟩
    have hnmem : v ∉ (G.neighborFinset p).erase u :=
      fun h => hno ((G.mem_neighborFinset p v).mp (mem_erase.mp h).2)
    rw [eqZ]
    unfold Z
    rw [erase_eq_of_notMem hnmem]
    have h := erase_le_add (G.neighborFinset p) u
    rw [G.card_neighborFinset_eq_degree] at h
    have := H.minDegree p
    omega
  let P : Fans V C := {
    D := D
    L := common G v u
    T := core G v u
    f := col v
    g := col u
    X := X
    d := fun x => G.degree x
    many := by
      have h := erase_le_add (G.neighborFinset u) v
      rw [G.card_neighborFinset_eq_degree] at h
      unfold D
      omega
    inc := sub
    sep := by
      intro p h h'
      have h₁ := (common_spec h).1.2
      have h₂ := (core_spec h').2.2
      omega
    left := fun x hx y hy => H.proper v x y (common_spec hx).1.1 (common_spec hy).1.1
    right := fun x hx y hy => H.proper u x y (dp hx).2 (dp hy).2
    enough := by
      intro p _
      have h := zsize p
      have := H.minDegree p
      omega
    size := fun p _ => zsize p
    large := hlarge
    top := by
      intro p hp
      have h := zsize p
      have := (core_spec hp).2.2
      omega
  }
  have rule : Rule P F := by
    constructor
    · intro x hx hf
      change col v x ∈ (core G v u).image (col v) at hf
      obtain ⟨y, hy, he⟩ := mem_image.mp hf
      have heq := H.proper v y x (core_spec hy).2.1 (common_spec hx).1.1 he
      exact P.sep x hx (heq ▸ hy)
    · intro x hx p hp hxp helig c hc hcx hcp hct
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      obtain ⟨hyu, hvy, hdy⟩ := core_spec hy
      obtain ⟨⟨hvx, hdx⟩, _, hxu, _⟩ := common_spec hx
      obtain ⟨hpv, hup⟩ := dp hp
      have hyp : y ≠ p := by
        rintro rfl
        exact hct hy rfl
      intro t ht
      change t ∈ (Z p).image (col p) at ht
      obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
      obtain ⟨hqv, hqu, hpq⟩ := zq hq
      exact edge_restriction H hv hu huv.symm hvx hxu.symm hdx hup hpv hxp helig
        hvy hdy hyu hyp hcx hcp hpq hqu hqv
  have eqF : F.card = (core G v u).card := card_image_of_injOn
    (fun i hi j hj => H.proper v i j (core_spec hi).2.1 (core_spec hj).2.1)
  have bounds := rule.bounds ⟨r, hr⟩
  rw [eqF] at bounds
  exact bounds

end Graph
end Pair

open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The two-high-vertex input used in discharging. -/
theorem pair_bound (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → V → C)
    (H : Restrictions G col) :
    ∀ v u, 7 ≤ G.degree v → (common G v u).Nonempty →
      m G v ≤ 2 + (if G.Adj v u then 1 else 0) ∧
      (m G v = 3 → (common G v u).card ≤ 4 ∧
        ((common G v u).filter fun x => G.degree x = 5).card ≤ 1) := by
  intro v u hv hn
  obtain ⟨hsize, htwo⟩ := Pair.count_at_pair H hv hn
  obtain ⟨x, hx⟩ := hn
  have hu := (Pair.common_spec hx).2.2.2
  let S := (G.neighborFinset v).filter fun x => ¬ G.degree x ≤ 5
  have he : (Pair.core G v u).card + (if G.Adj v u then 1 else 0) = m G v := by
    change (S.erase u).card + (if G.Adj v u then 1 else 0) = S.card
    by_cases h : G.Adj v u
    · have hm : u ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr h, by omega⟩
      rw [ite_eq_left h, card_erase_add_one hm]
    · have hn' : u ∉ S := fun h' => h ((G.mem_neighborFinset v u).mp (mem_filter.mp h').1)
      rw [ite_eq_right h, erase_eq_of_notMem hn', Nat.add_zero]
  constructor
  · omega
  · intro h
    apply htwo
    split at he <;> omega

end Rainbow6.Charge

