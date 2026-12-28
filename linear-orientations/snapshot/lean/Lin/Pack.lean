import Lin.Frac
import Lin.Round

/-! # Edge-disjoint integral bases with nearly prescribed indegrees -/

open Finset Packing

namespace Lin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A base of the count matroid `N_κ` inside `G`: arcs of `G`, no edge in both directions, count condition, size `κ(n-1)`. -/
structure IsBase (G : SimpleGraph V) (κ : ℕ) (F : Finset (V × V)) : Prop where
  adj : ∀ a ∈ F, G.Adj a.1 a.2
  anti : ∀ a ∈ F, a.swap ∉ F
  count : ∀ S W : Finset V, S.Nonempty → Disjoint S W → ((F.filter (Ind S W)).card : ℤ) ≤ bf κ S W
  card : (F.card : ℤ) = κ * ((Fintype.card V : ℤ) - 1)

/-- The `i`-th slice of a set of pairs. -/
def slice {Y ι : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq ι] (A : Finset (Y × ι)) (i : ι) : Finset Y :=
  univ.filter fun a => (a, i) ∈ A

theorem mem_slice {Y ι : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq ι] {A : Finset (Y × ι)} {i : ι} {a : Y} :
    a ∈ slice A i ↔ (a, i) ∈ A := by simp [slice]

theorem sum_slice {Y ι M : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (A : Finset (Y × ι)) (x : Y × ι → M) : ∑ e ∈ A, x e = ∑ i, ∑ a ∈ slice A i, x (a, i) := by
  have h : ∑ e ∈ A, x e = ∑ e : Y × ι, if e ∈ A then x e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  rw [slice, sum_filter]

/-- The direct sum of matroid rank functions on a common ground set. -/
def sumRank {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι] (ρ : ι → RankFn Y) : RankFn (Y × ι) where
  r A := ∑ i, (ρ i).r (slice A i)
  empty := sum_eq_zero fun i _ => by
    have : slice (∅ : Finset (Y × ι)) i = ∅ := by ext; simp [mem_slice]
    rw [this, (ρ i).empty]
  mono h := sum_le_sum fun i _ => (ρ i).mono fun a ha => mem_slice.2 (h (mem_slice.1 ha))
  submod A B := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h1 : slice (A ∩ B) i = slice A i ∩ slice B i := by ext; simp [mem_slice]
    have h2 : slice (A ∪ B) i = slice A i ∪ slice B i := by ext; simp [mem_slice]
    rw [h1, h2]
    exact (ρ i).submod _ _
  single e := by
    rw [sum_eq_single e.2]
    · refine le_trans ((ρ e.2).mono (B := {e.1}) fun a ha => ?_) ((ρ e.2).single e.1)
      rw [mem_slice, mem_singleton] at ha
      rw [mem_singleton, ← ha]
    · intro i _ hi
      have : slice {e} i = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => hi ?_
        rw [mem_slice, mem_singleton] at ha
        rw [← ha]
      rw [this, (ρ i).empty]
    · intro h; exact absurd (mem_univ _) h

/-- A weight that is at most `1` and satisfies the count condition is dominated by a rank function with the partition formula. -/
theorem sum_le_rank {Y : Type*} [Fintype Y] [DecidableEq Y] (arc : Y → V × V) {κ : ℕ} (ρ : RankFn Y) (z : Y → ℝ)
    (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1)
    (hz : ∀ S W : Finset V, S.Nonempty → Disjoint S W → ∑ a ∈ univ.filter (fun a => Ind S W (arc a)), z a ≤ (bf κ S W : ℝ))
    (A : Finset Y) (P : Finset (Finset V × Finset V)) (hP : IsPart P)
    (hA : ρ.r A = ∑ X ∈ P, bf κ X.1 X.2 + ((A.filter fun a => ∀ X ∈ P, ¬ Ind X.1 X.2 (arc a)).card : ℤ)) :
    ∑ a ∈ A, z a ≤ ρ.r A := by
  rw [hA]
  push_cast
  rw [← sum_filter_add_sum_filter_not A (fun a => ∃ X ∈ P, Ind X.1 X.2 (arc a))]
  refine add_le_add ?_ ?_
  · calc ∑ a ∈ A.filter (fun a => ∃ X ∈ P, Ind X.1 X.2 (arc a)), z a
        ≤ ∑ a ∈ P.biUnion (fun X => univ.filter fun a => Ind X.1 X.2 (arc a)), z a := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => hz0 a
          obtain ⟨X, hX, h⟩ := (mem_filter.1 ha).2
          exact mem_biUnion.2 ⟨X, hX, mem_filter.2 ⟨mem_univ _, h⟩⟩
      _ ≤ ∑ X ∈ P, ∑ a ∈ univ.filter (fun a => Ind X.1 X.2 (arc a)), z a :=
          (sum_biUnion fun X hX Y hY hXY => disjoint_left.2 fun a ha hb =>
            disjoint_left.1 (hP.pair X hX Y hY hXY) (mem_filter.1 ha).2.1 (mem_filter.1 hb).2.1).le
      _ ≤ ∑ X ∈ P, (bf κ X.1 X.2 : ℝ) := sum_le_sum fun X hX => hz _ _ (hP.nonempty X hX) (hP.disj X hX)
  · calc ∑ a ∈ A.filter (fun a => ¬ ∃ X ∈ P, Ind X.1 X.2 (arc a)), z a
        ≤ ∑ a ∈ A.filter (fun a => ¬ ∃ X ∈ P, Ind X.1 X.2 (arc a)), (1 : ℝ) := sum_le_sum fun a _ => hz1 a
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext a
          simp

omit [DecidableEq V] in
/-- A sum over the arcs of `G` of a function that vanishes outside `G`. -/
theorem sum_arcs {G : SimpleGraph V} [DecidableRel G.Adj] (z : V × V → ℝ) (hz : ∀ a, ¬ G.Adj a.1 a.2 → z a = 0) (p : V × V → Prop)
    [DecidablePred p] :
    ∑ a ∈ univ.filter (fun a : {a : V × V // G.Adj a.1 a.2} => p a.1), z a.1 = ∑ a ∈ univ.filter p, z a := by
  rw [sum_filter, sum_filter, ← sum_subtype (univ.filter fun a : V × V => G.Adj a.1 a.2) (by simp) fun a => if p a then z a else 0]
  refine sum_subset (subset_univ _) fun a _ ha => ?_
  have : z a = 0 := hz a fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
  simp [this]

/-- **Edge-disjoint bases.** Several values `κ i`, and deficiencies `r i ≤ 1` with `∑ r i ≤ κ i`; the total load `2 ∑ κ i / k` is less than `2/3`. -/
theorem exists_bases {G : SimpleGraph V} {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → ℕ) (hκ : ∀ i, 1 ≤ κ i)
    (hk : 3 * ∑ i, κ i < k) (hG : IsKConnected G k) (r : ι → V → ℕ) (hr1 : ∀ i v, r i v ≤ 1) (hr : ∀ i, ∑ v, r i v ≤ κ i) :
    ∃ B : ι → Finset (V × V), (∀ i, IsBase G (κ i) (B i)) ∧ (∀ i h, ((B i).filter (·.2 = h)).card + r i h ≤ κ i + 3) ∧
      ∀ i j, i ≠ j → ∀ a ∈ B i, a ∉ B j ∧ a.swap ∉ B j := by
  classical
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hκle : ∀ i, κ i ≤ ∑ i, κ i := fun i => single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose z hz0 hzk hzG hzs hzc hzr using fun i =>
    exists_frac (hκ i) (by have := hκle i; omega) hG (r i) (hr1 i) (hr i)
  let Y := {a : V × V // G.Adj a.1 a.2}
  choose ρ hρ1 hρ2 hρ3 using fun i => count_matroid (V := V) (Z := Y) (fun a => a.1) (hκ i) le_rfl
  have hVne : (univ : Finset V).Nonempty := card_pos.1 (by rw [card_univ]; have := hG.1; omega)
  have hz1 : ∀ i a, z i a ≤ 1 := fun i a => (hzk i a).trans (by
    rw [div_le_one hkR]; have := hκle i; exact_mod_cast (show κ i ≤ k by omega))
  have hrank : ∀ i (A : Finset Y), ∑ a ∈ A, z i a.1 ≤ (ρ i).r A := fun i A => by
    obtain ⟨P, hP, hA⟩ := hρ2 i A
    refine sum_le_rank (κ := κ i) (fun a : Y => a.1) (ρ i) (fun a => z i a.1) (fun a => hz0 i _) (fun a => hz1 i _) ?_ A P hP
      (by simpa using hA)
    intro S W hS hSW
    rw [sum_arcs (z i) (hzG i) (Ind S W)]
    convert hzc i S W hS hSW
  have htot : ∀ i, ∑ a : Y, z i a.1 = κ i * ((Fintype.card V : ℝ) - 1) := fun i => by
    rw [← hzs i]
    simpa using sum_arcs (z i) (hzG i) (fun _ => True)
  have hr : ∀ i, (ρ i).r univ = κ i * ((Fintype.card V : ℤ) - 1) := fun i => by
    refine le_antisymm ?_ ?_
    · have := hρ3 i univ univ ∅ hVne (disjoint_empty_right _) (fun a _ => by simp [Ind])
      simpa [bf] using this
    · have := hrank i univ
      rw [htot i] at this
      exact_mod_cast this
  have hκk : 2 * (∑ i, κ i : ℕ) / (k : ℝ) < 2 / 3 := by
    rw [div_lt_div_iff₀ hkR (by norm_num)]
    have : (3 : ℝ) * (∑ i, κ i : ℕ) < k := by exact_mod_cast hk
    linarith
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := rounding (Z := Y × ι) (P := Sym2 V) (Q := V × ι) (sumRank ρ) (fun e => s(e.1.1.1, e.1.1.2))
    (fun e => (e.1.1.2, e.2)) (2 * (∑ i, κ i : ℕ) / (k : ℝ)) hκk (fun q => κ q.2 - r q.2 q.1) (fun e => z e.2 e.1.1)
    (fun e => hz0 _ _)
    (fun A => by
      rw [sum_slice]
      simp only [sumRank]
      push_cast
      exact sum_le_sum fun i _ => hrank i _)
    (by
      rw [sum_slice]
      simp only [sumRank]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      have : slice (univ : Finset (Y × ι)) i = univ := by ext; simp [mem_slice]
      rw [this, hr i, htot i]
      push_cast; rfl)
    (fun p => by
      rw [sum_slice]
      push_cast
      rw [mul_sum, sum_div]
      refine sum_le_sum fun i _ => ?_
      induction p using Sym2.ind with
      | _ u v =>
      have hc : (slice (univ.filter fun e : Y × ι => s(e.1.1.1, e.1.1.2) = s(u, v)) i).card ≤ 2 := by
        rw [← card_map (Function.Embedding.subtype _)]
        refine (card_le_card (t := {(u, v), (v, u)}) fun a ha => ?_).trans card_le_two
        obtain ⟨⟨a, ha'⟩, hb, rfl⟩ := mem_map.1 ha
        rw [mem_slice, mem_filter] at hb
        have h := hb.2
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
        · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))
      refine (sum_le_card_nsmul _ _ ((κ i : ℝ) / k) fun a _ => hzk i a.1).trans ?_
      rw [nsmul_eq_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
    (fun q => by
      obtain ⟨h, j⟩ := q
      have h1 : r j h ≤ κ j := (hr1 j h).trans (hκ j)
      push_cast [Nat.cast_sub h1]
      refine le_trans ?_ (hzr j h)
      rw [sum_slice, sum_eq_single j]
      · have : slice (univ.filter fun e : Y × ι => (e.1.1.2, e.2) = (h, j)) j = univ.filter fun a : Y => a.1.2 = h := by
          ext; simp [mem_slice]
        rw [this, sum_arcs (z j) (hzG j) (fun a => a.2 = h), sum_filter, Fintype.sum_prod_type]
        simp
      · intro i _ hi
        refine sum_eq_zero fun a ha => absurd ?_ hi
        rw [mem_slice, mem_filter] at ha
        exact (Prod.ext_iff.1 ha.2).2
      · intro h; exact absurd (mem_univ _) h)
  have hmem : ∀ i a, a ∈ (slice B i).map (Function.Embedding.subtype _) ↔ ∃ h : G.Adj a.1 a.2, ((⟨a, h⟩ : Y), i) ∈ B := fun i a => by
    simp [mem_slice]
  have hinj : ∀ e ∈ B, ∀ e' ∈ B, s(e.1.1.1, e.1.1.2) = s(e'.1.1.1, e'.1.1.2) → e = e' := fun e he e' he' h =>
    card_le_one.1 (hB3 s(e'.1.1.1, e'.1.1.2)) e (mem_filter.2 ⟨he, h⟩) e' (mem_filter.2 ⟨he', rfl⟩)
  have hind : ∀ i, (ρ i).Indep (slice B i) := fun i A => by
    have h := hB2 (A ×ˢ {i})
    simp only [sumRank] at h
    rw [sum_eq_single i] at h
    · have h1 : slice (A ×ˢ {i}) i = A := by ext; simp [mem_slice]
      rw [h1] at h
      refine le_trans ?_ h
      refine Int.ofNat_le.2 (card_le_card_of_injOn (fun a => (a, i)) (fun a ha => ?_) fun a _ b _ h => (Prod.ext_iff.1 h).1)
      have ha := mem_inter.1 (mem_coe.1 ha)
      exact mem_coe.2 (mem_inter.2 ⟨mem_slice.1 ha.1, mem_product.2 ⟨ha.2, mem_singleton_self _⟩⟩)
    · intro j _ hj
      have : slice (A ×ˢ {i}) j = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => hj ?_
        rw [mem_slice, mem_product] at ha
        exact mem_singleton.1 ha.2
      rw [this, (ρ j).empty]
    · intro h; exact absurd (mem_univ _) h
  have hle : ∀ i, ((slice B i).card : ℤ) ≤ (ρ i).r univ := fun i => by
    have := hind i univ
    rwa [inter_univ] at this
  have hcard : ∀ i, ((slice B i).card : ℤ) = (ρ i).r univ := by
    have h1 : ∑ i, ((slice B i).card : ℤ) = ∑ i, (ρ i).r univ := by
      have h2 : (B.card : ℤ) = ∑ i, ((slice B i).card : ℤ) := by
        rw [card_eq_sum_ones, sum_slice]; push_cast; simp
      rw [← h2, hB1]
      simp only [sumRank]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      ext; simp [mem_slice]
    intro i
    exact (sum_eq_sum_iff_of_le fun i _ => hle i).1 h1 i (mem_univ i)
  refine ⟨fun i => (slice B i).map (Function.Embedding.subtype _), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    exact ((hmem i a).1 ha).1
  · intro a ha ha'
    obtain ⟨h, hb⟩ := (hmem i a).1 ha
    obtain ⟨h', hb'⟩ := (hmem i a.swap).1 ha'
    have := hinj _ hb _ hb' Sym2.eq_swap
    have h2 : a = a.swap := congrArg (fun e : Y × ι => e.1.1) this
    exact h.ne (congrArg Prod.fst h2)
  · intro S W hS hSW
    rw [filter_map, card_map]
    have := hρ1 i _ (hind i) S W hS hSW
    rw [Nat.cast_one, one_mul] at this
    exact this
  · rw [card_map, hcard i, hr i]
  · intro i h
    have h1 : r i h ≤ κ i := (hr1 i h).trans (hκ i)
    have h2 := hB4 (h, i)
    have h3 : (((slice B i).map (Function.Embedding.subtype _)).filter (·.2 = h)).card ≤
        (B.filter fun e => (e.1.1.2, e.2) = (h, i)).card := by
      rw [filter_map, card_map]
      refine card_le_card_of_injOn (fun a => (a, i)) (fun a ha => ?_) fun a _ b _ h => (Prod.ext_iff.1 h).1
      have ha := mem_filter.1 (mem_coe.1 ha)
      refine mem_coe.2 (mem_filter.2 ⟨mem_slice.1 ha.1, ?_⟩)
      have := ha.2
      simp only [Function.comp, Function.Embedding.subtype_apply] at this
      simp [this]
    simp only at h2 ⊢
    omega
  · intro i j hij a ha
    obtain ⟨h, hb⟩ := (hmem i a).1 ha
    refine ⟨fun ha' => ?_, fun ha' => ?_⟩
    · obtain ⟨h', hb'⟩ := (hmem j a).1 ha'
      exact hij (congrArg Prod.snd (hinj _ hb _ hb' rfl))
    · obtain ⟨h', hb'⟩ := (hmem j a.swap).1 ha'
      exact hij (congrArg Prod.snd (hinj _ hb _ hb' Sym2.eq_swap))

end Lin
