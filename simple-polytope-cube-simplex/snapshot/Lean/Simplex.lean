import Flags

namespace Kalai.Cell
open Finset

/-- Each edge has only its two specified endpoints. -/
def Thin (P : Cell) : Prop :=
  ∀ x ∈ P.V, ∀ i ∈ P.D x, ∀ y ∈ P.V, (P.D x).erase i ⊆ P.D y →
    y = x ∨ y = P.go x i

/-- Some edge leaves every nonempty proper vertex subset. -/
def Connected (P : Cell) : Prop :=
  ∀ S : Finset ℕ, S ⊂ P.V → S.Nonempty → ∃ y ∈ S, ∃ j ∈ P.D y, P.go y j ∉ S

variable {P : Cell} {r x a : ℕ}

/-- If all pivot labels at x coincide, x and its neighbors form a closed
component with exactly r + 1 vertices. -/
theorem simplexAt (h : P.Valid r) (ht : P.Thin) (hc : P.Connected) (hx : x ∈ P.V)
    (ha : ∀ i ∈ P.D x, P.lab x i = a) : P.V.card = r + 1 := by
  let S := insert x ((P.D x).image (P.go x))
  have hmem (i : ℕ) (hi : i ∈ P.D x) : P.go x i ∈ S :=
    mem_insert_of_mem (mem_image.mpr ⟨i, hi, rfl⟩)
  have hy (i : ℕ) (hi : i ∈ P.D x) : P.go x i ∈ P.V := (h.step x hx i hi).2.1
  have hrow (i : ℕ) (hi : i ∈ P.D x) :
      P.D (P.go x i) = insert a ((P.D x).erase i) := by
    rw [(h.step x hx i hi).2.2, ha i hi]
  have hd (i : ℕ) (hi : i ∈ P.D x) : i ∉ P.D (P.go x i) := by
    have hne : i ≠ a := by
      have hn := (h.step x hx i hi).1
      rw [ha i hi] at hn
      exact fun e => hn (e ▸ hi)
    rw [hrow i hi]
    simp [hne]
  have hdiff (i : ℕ) (hi : i ∈ P.D x) : P.go x i ≠ x := by
    intro he
    exact hd i hi (by rw [he]; exact hi)
  have hinj : Set.InjOn (P.go x) ↑(P.D x) := by
    intro i hi j hj he
    by_contra hne
    apply hd i hi
    rw [he, hrow j hj]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hi⟩)
  have hS : S = P.V := by
    have hsub : S ⊆ P.V := by
      apply insert_subset hx
      intro y hy'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy'
      exact hy i hi
    by_contra hne
    obtain ⟨y, hyS, j, hj, hout⟩ :=
      hc S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) ⟨x, mem_insert_self _ _⟩
    apply hout
    rcases mem_insert.mp hyS with rfl | hy'
    · exact hmem j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy'
    rw [hrow i hi] at hj
    rcases mem_insert.mp hj with hja | hj'
    · subst j
      have hs : (P.D (P.go x i)).erase a ⊆ P.D x := by
        rw [hrow i hi]
        intro b hb
        obtain ⟨hbne, hbi⟩ := mem_erase.mp hb
        exact (mem_erase.mp ((mem_insert.mp hbi).resolve_left hbne)).2
      have he := (ht _ (hy i hi) a (by rw [hrow i hi]; exact mem_insert_self _ _) x hx hs).resolve_left
        (Ne.symm (hdiff i hi))
      rw [← he]
      exact mem_insert_self _ _
    · obtain ⟨hji, hjx⟩ := mem_erase.mp hj'
      have hs : (P.D (P.go x i)).erase j ⊆ P.D (P.go x j) := by
        rw [hrow i hi, hrow j hjx]
        intro b hb
        obtain ⟨hbne, hbi⟩ := mem_erase.mp hb
        rcases mem_insert.mp hbi with hba | hb'
        · exact mem_insert.mpr (.inl hba)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hbne, (mem_erase.mp hb').2⟩)
      have hjy : j ∈ P.D (P.go x i) := by
        rw [hrow i hi]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hji, hjx⟩)
      have he := (ht _ (hy i hi) j hjy _ (hy j hjx) hs).resolve_left
        (fun e => hji (hinj hjx hi e))
      rw [← he]
      exact hmem j hjx
  have hx' : x ∉ (P.D x).image (P.go x) := by
    intro hm
    obtain ⟨i, hi, he⟩ := mem_image.mp hm
    exact hdiff i hi he
  rw [← hS]
  unfold S
  rw [card_insert_of_notMem hx', card_image_of_injOn hinj, h.rank x hx]

/-- A large fiber of the label map gives a simplex in the face spanned by
any ℓ of its directions. Only ℓ-faces need the two graph assumptions. -/
theorem simplexOrBound (h : P.Valid r) (ℓ : ℕ)
    (ht : ∀ s ∈ P.faces ℓ, (P.face s).Thin)
    (hc : ∀ s ∈ P.faces ℓ, (P.face s).Connected) :
    (∃ s ∈ P.faces ℓ, (P.face s).V.card = ℓ + 1) ∨
    (∀ x ∈ P.V, ∀ i ∈ P.D x, ((P.D x).filter (fun a => P.lab x a = P.lab x i)).card ≤ ℓ - 1) := by
  by_cases hex : ∃ s ∈ P.faces ℓ, (P.face s).V.card = ℓ + 1
  · exact .inl hex
  right
  intro x hx i _
  by_contra hbig
  obtain ⟨t, htf, hcard⟩ := exists_subset_card_eq
    (show ℓ ≤ ((P.D x).filter (fun a => P.lab x a = P.lab x i)).card by omega)
  have htx : t ⊆ P.D x := htf.trans (filter_subset _ _)
  let s := P.D x \ t
  have hs : s ∈ P.faces ℓ :=
    mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨t, mem_powersetCard.mpr ⟨htx, hcard⟩, rfl⟩⟩
  have hfx : x ∈ (P.face s).V := mem_face.mpr ⟨hx, sdiff_subset⟩
  apply hex
  refine ⟨s, hs, simplexAt (faceValid h hs) (ht s hs) (hc s hs) hfx (a := P.lab x i) ?_⟩
  intro j hj
  change j ∈ P.D x \ (P.D x \ t) at hj
  rw [Finset.sdiff_sdiff_eq_self htx] at hj
  exact (mem_filter.mp (htf hj)).2

end Kalai.Cell
