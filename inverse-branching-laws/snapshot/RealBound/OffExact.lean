import RealBound.OffUse

/-! # Exact count at nonzero levels

Each nonempty subset of the data coordinates prescribes one solution.
The strict comparison in `Off` proves uniqueness. Here the explicit roots
vary continuously in the level, so the intermediate value theorem supplies
existence for each choice.
-/

noncomputable section
namespace «GL».Excess
open scoped Classical
variable {I : Type*} [Fintype I]

private def radius (D : ℝ) : ℝ := (Real.sqrt (D^2 + 8) - D)/4

private lemma radius_spec {D : ℝ} (hd : 1 ≤ D) :
    0 < radius D ∧ D * radius D = 1 - 2 * radius D ^ 2 := by
  have h : D < Real.sqrt (D^2+8) := (Real.lt_sqrt (by linarith)).mpr (by linarith)
  have he := Real.sq_sqrt (show 0 ≤ D^2+8 by positivity)
  unfold radius
  constructor <;> nlinarith

private def branch (S : Set I) (c : I → ℝ) (D : ℝ) (i : I) : ℝ :=
  let d := Real.sqrt ((D+2)^2 - 4*(1-c i))
  if i ∈ S then (D+2+d)/2 else (D+2-d)/2

omit [Fintype I] in
private lemma branch_spec (S : Set I) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4)
    {D : ℝ} (hd : 1 ≤ D) (i : I) :
    0 < branch S c D i ∧ branch S c D i < D+2 ∧
    (branch S c D i - 1)^2 - c i = D * branch S c D i ∧
    (1 < branch S c D i ↔ i ∈ S) ∧ (i ∈ S → D < branch S c D i) := by
  obtain ⟨h₁,h₂⟩ := hc i
  have hp : 0 < (D+2)^2 - 4*(1-c i) := by nlinarith
  have hl : D < Real.sqrt ((D+2)^2 - 4*(1-c i)) :=
    (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
  have hu : Real.sqrt ((D+2)^2 - 4*(1-c i)) < D+2 :=
    (Real.sqrt_lt hp.le (by linarith)).mpr (by linarith)
  have he := Real.sq_sqrt hp.le
  by_cases h : i ∈ S
  · simp only [branch, if_true, h, iff_true, true_implies]
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by linarith⟩
  · simp only [branch, if_false, h, iff_false, false_implies, and_true]
    refine ⟨by linarith, by linarith, by nlinarith, by linarith⟩

private lemma branch_exists [Nonempty I] {G : ℝ} (hG : 4 ≤ G) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4) (S : Set I) (hS : S.Nonempty) :
    ∃ p : OffFamily G c, ∀ i, 1 < p.val.2.2 i ↔ i ∈ S := by
  let n := (Fintype.card I : ℝ)
  have hn : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn0 : 0 < n := by linarith
  have hG0 : 0 < G := by linarith
  let target := G + 1/(100*n)
  let B := 1 + target * (100*n^2)
  let H := fun D => G * radius D + (∑ i, branch S c D i)/(100*n^2)
  have hcon : Continuous H := by
    have he (i : I) : Continuous (fun D => branch S c D i) := by
      by_cases h : i ∈ S <;> simp [branch, h] <;> fun_prop
    have hy : Continuous (fun D => ∑ i, branch S c D i) :=
      continuous_finset_sum _ (fun i _ => he i)
    unfold H radius
    exact (continuous_const.mul (by fun_prop)).add (hy.div_const _)
  have hleft : H 1 ≤ target := by
    have hs : (∑ i, branch S c 1 i) ≤ n * 3 := by
      have h := Finset.sum_le_card_nsmul Finset.univ (branch S c 1) 3
        (fun i _ => by linarith [(branch_spec S hc (le_refl 1) i).2.1])
      simpa only [Finset.card_univ,nsmul_eq_mul] using h
    have hb : (∑ i, branch S c 1 i)/(100*n^2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hr : radius 1 ≤ 3/4 := by nlinarith [(radius_spec (le_refl 1)).2]
    unfold H target
    linarith [mul_le_mul_of_nonneg_left hr hG0.le, show 0 < 1/(100*n) by positivity]
  have hB : 1 ≤ B := by
    unfold B target
    exact le_add_of_nonneg_right (by positivity)
  have hright : target ≤ H B := by
    obtain ⟨i,hi⟩ := hS
    have hsum := Finset.single_le_sum (f := branch S c B)
      (fun j _ => (branch_spec S hc hB j).1.le) (Finset.mem_univ i)
    have hb : target ≤ (∑ j, branch S c B j)/(100*n^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have ha := (branch_spec S hc hB i).2.2.2.2 hi
      unfold B at *
      linarith
    exact hb.trans (le_add_of_nonneg_left (mul_nonneg hG0.le (radius_spec hB).1.le))
  obtain ⟨D,hD,he⟩ := intermediate_value_Icc hB hcon.continuousOn
    (show target ∈ Set.Icc (H 1) (H B) from ⟨hleft,hright⟩)
  have hd : 1 ≤ D := hD.1
  obtain ⟨hr,hq⟩ := radius_spec hd
  refine ⟨⟨(D,radius D,branch S c D),hr,fun i => (branch_spec S hc hd i).1,
    (show D ≠ 0 by linarith),hq,fun i => (branch_spec S hc hd i).2.2.1,he⟩,?_⟩
  exact fun i => (branch_spec S hc hd i).2.2.2.1

/-- Exactly one solution for each nonempty set of upper roots. -/
theorem off_count [Nonempty I] (G : ℝ) (hG : 4 ≤ G)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 / 4) (hz : ∃ i, c i = 0) :
    Nat.card (OffFamily G c) = 2 ^ Fintype.card I - 1 := by
  have hn1 : 1 ≤ (Fintype.card I : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let code : OffFamily G c → {S : Set I // S ≠ ∅} :=
    fun p => ⟨{i | 1 < p.val.2.2 i}, Set.nonempty_iff_ne_empty.mp
      (off_bounds hG rfl hn1 hc hz p.property).2⟩
  have hbij : Function.Bijective code := by
    constructor
    · rintro ⟨⟨D,r,y⟩,h⟩ ⟨⟨E,s,z⟩,g⟩ he
      have hsame (i : I) : 1 < y i ↔ 1 < z i :=
        Set.ext_iff.mp (congrArg Subtype.val he) i
      exact Subtype.ext (le_antisymm (off_le hG rfl hn1 hc hz h g hsame)
        (off_le hG rfl hn1 hc hz g h (fun i => (hsame i).symm)))
    · rintro ⟨S,hS⟩
      obtain ⟨p,hp⟩ := branch_exists hG c hc S (Set.nonempty_iff_ne_empty.mpr hS)
      exact ⟨p,Subtype.ext (Set.ext hp)⟩
  rw [Nat.card_eq_of_bijective code hbij, Nat.card_eq_fintype_card]
  change Fintype.card {S : Set I // ¬ S = ∅} = _
  rw [Fintype.card_subtype_compl (fun S : Set I => S = ∅), Fintype.card_set]
  simp

theorem other_count {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ 1/4) :
    Nat.card {x : Vec k n // ∃ D : ℝ, D ≠ 0 ∧ Good δ D x} = 2^(k*n)-1 := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hG,hc,hz⟩ := zeroGap_bounds hk hn hd hu
  rw [← Nat.card_congr (otherEquiv k n δ), off_count _ hG _ hc hz]
  simp [DataIx]

end «GL».Excess
