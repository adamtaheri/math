import Mathlib

/-! # A finite grid cut out by inequalities

Rescaled quadratic grid from DannyExperiments (2026),
https://doi.org/10.5281/zenodo.21875290. The first radicand requires
0 ≤ t ≤ 1/2, and every other radicand removes one open interval.
-/
noncomputable section
namespace «GL».Excess
open Finset

variable {n : ℕ}

def test (i : Fin n) (t m : ℝ) : ℝ :=
  if i.val = 0 then t * (m/2 - t)
  else (t - (i.val - 1 : ℝ) * m / (2 * (n - 1 : ℝ))) *
       (t - i.val * m / (2 * (n - 1 : ℝ)))

def grid (k : Fin n) : ℝ := k.val / (2 * (n - 1 : ℝ))

theorem test_zero (n : ℕ) [NeZero n] : test (0 : Fin n) 0 1 = 0 := by
  simp [test]

private theorem den_pos (hn : 2 ≤ n) : 0 < 2 * ((n : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem grid_bounds (hn : 2 ≤ n) (k : Fin n) : 0 ≤ grid k ∧ grid k ≤ 1/2 := by
  have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact ⟨div_nonneg (by positivity) (den_pos hn).le, (div_le_iff₀ (den_pos hn)).mpr (by linarith)⟩

theorem grid_injective (hn : 2 ≤ n) : Function.Injective (@grid n) := by
  intro i k h
  apply Fin.ext
  exact_mod_cast (div_left_inj' (den_pos hn).ne').mp h

theorem test_bounds (hn : 2 ≤ n) (i k : Fin n) :
    0 ≤ test i (grid k) 1 ∧ test i (grid k) 1 ≤ 1 := by
  obtain ⟨h0, h1⟩ := grid_bounds hn k
  unfold test
  split
  · exact ⟨mul_nonneg h0 (by linarith), mul_le_one₀ (by linarith) (by linarith) (by linarith)⟩
  next hi =>
    rw [mul_one, mul_one]
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj : (j.val : ℝ) = (i.val : ℝ) - 1 := by
      dsimp [j]
      rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
    rw [← hj]
    change 0 ≤ (grid k - grid j) * (grid k - grid i) ∧ (grid k - grid j) * (grid k - grid i) ≤ 1
    obtain ⟨hi0, hi1⟩ := grid_bounds hn i
    obtain ⟨hj0, hj1⟩ := grid_bounds hn j
    have hji : grid j ≤ grid i :=
      div_le_div_of_nonneg_right (by linarith) (den_pos hn).le
    rcases le_or_gt i.val k.val with hik | hik
    · have hik' : grid i ≤ grid k :=
        div_le_div_of_nonneg_right (by exact_mod_cast hik) (den_pos hn).le
      exact ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by linarith)
        (by linarith) (by linarith)⟩
    · have hkj : k.val ≤ j.val := by dsimp [j]; omega
      have hkj' : grid k ≤ grid j :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkj) (den_pos hn).le
      rw [show (grid k - grid j) * (grid k - grid i) = (grid j - grid k) * (grid i - grid k)
        by ring]
      exact ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by linarith)
        (by linarith) (by linarith)⟩

theorem grid_iff (hn : 2 ≤ n) (t : ℝ) :
    (∀ i : Fin n, 0 ≤ test i t 1) ↔ ∃ k : Fin n, t = grid k := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    simp only [test, if_true] at h0
    have ht : 0 ≤ t ∧ t ≤ 1/2 := by
      rcases mul_nonneg_iff.mp h0 with a | a <;> constructor <;> linarith
    let D : ℝ := 2 * (n - 1 : ℝ)
    let j := ⌊t * D⌋₊
    have hd : 0 < D := den_pos hn
    have hlow : (j : ℝ) ≤ t * D := Nat.floor_le (mul_nonneg ht.1 hd.le)
    have hhigh : t * D < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcap : t * D ≤ (n : ℝ) - 1 := by
      have hp := mul_le_mul_of_nonneg_right ht.2 hd.le
      dsimp [D] at *
      linarith
    have hj : j < n := by
      exact_mod_cast (show (j : ℝ) < n by linarith)
    refine ⟨⟨j,hj⟩, (eq_div_iff hd.ne').mpr ?_⟩
    change t * D = (j : ℝ)
    by_contra he
    have hlt : (j : ℝ) < t * D := lt_of_le_of_ne hlow (Ne.symm he)
    have hj' : j + 1 < n := by
      exact_mod_cast (show (j : ℝ) + 1 < n by linarith)
    have hc := h ⟨j+1,hj'⟩
    simp only [test, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      mul_one] at hc
    exact (not_lt.mpr hc) (mul_neg_of_pos_of_neg (sub_pos.mpr ((div_lt_iff₀ hd).mpr hlt))
      (sub_neg.mpr ((lt_div_iff₀ hd).mpr hhigh)))
  · rintro ⟨k,rfl⟩ i
    exact (test_bounds hn i k).1

/-- Every grid point belongs to exactly two consecutive closed intervals,
where the outer constraint joins the final point to the first. -/
private theorem test_vanish (hn : 2 ≤ n) (i k : Fin n) :
    test i (grid k) 1 = 0 ↔
      i.val = k.val ∨ (i.val = k.val + 1 ∨ (i.val = 0 ∧ k.val + 1 = n)) := by
  have hd := den_pos hn
  unfold test grid
  split
  next hi =>
    rw [mul_eq_zero, div_eq_zero_iff, sub_eq_zero, eq_div_iff hd.ne']
    have hh : (1:ℝ) / 2 * (2 * ((n : ℝ) - 1)) = (k.val : ℝ) ↔ k.val + 1 = n := by
      rw [show (1:ℝ) / 2 * (2 * ((n : ℝ) - 1)) = (n : ℝ) - 1 by ring, sub_eq_iff_eq_add,
        eq_comm]
      norm_cast
    rw [hh, Nat.cast_eq_zero]
    rw [or_iff_left hd.ne']
    omega
  next hi =>
    rw [mul_one, mul_one, mul_eq_zero, sub_eq_zero, sub_eq_zero, div_left_inj' hd.ne',
      div_left_inj' hd.ne', eq_sub_iff_add_eq]
    norm_cast
    omega

theorem test_card (hn : 2 ≤ n) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => 0 < test i (grid k) 1)).card = n - 2 := by
  let j : Fin n := ⟨if k.val + 1 < n then k.val + 1 else 0, by split <;> omega⟩
  have hne : k ≠ j := by
    rw [Ne, Fin.ext_iff]
    dsimp [j]
    split <;> omega
  have he : (univ.filter (fun i : Fin n => 0 < test i (grid k) 1)) = univ \ {k,j} := by
    ext i
    have hp := (test_bounds hn i k).1
    rw [mem_filter, mem_sdiff, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff,
      lt_iff_le_and_ne, and_iff_right hp, Ne, (eq_comm : (0 : ℝ) = test i (grid k) 1 ↔ _), test_vanish hn]
    simp only [mem_univ, true_and]
    dsimp [j]
    split <;> omega
  rw [he, card_sdiff_of_subset (subset_univ _), card_pair hne, card_univ, Fintype.card_fin]

/-- Realizing all sign choices on the strictly positive radicands. -/
def grid_embedding (hn : 2 ≤ n) (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    (Fin (n-2) → Bool) ↪
    {y : Fin n → ℝ // (∀ i, 0 < y i ∧ y i ≤ 2) ∧ ∀ i, (y i-1)^2 = δ * test i (grid k) 1} := by
  let S := univ.filter (fun i : Fin n => 0 < test i (grid k) 1)
  let e : S ≃ Fin (n - 2) := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans (test_card hn k))
  let v := fun i : Fin n => Real.sqrt (δ * test i (grid k) 1)
  have hv (i : Fin n) : v i ^ 2 = δ * test i (grid k) 1 :=
    Real.sq_sqrt (mul_nonneg hδ.le (test_bounds hn i k).1)
  have hsmall (i : Fin n) : 0 ≤ v i ∧ v i ≤ 1/2 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hs := mul_le_mul_of_nonneg_left (test_bounds hn i k).2 hδ.le
    nlinarith [hv i]
  let signAt (b : Fin (n - 2) → Bool) (i : Fin n) : Bool :=
    if h : i ∈ S then b (e ⟨i,h⟩) else false
  let point (b : Fin (n - 2) → Bool) (i : Fin n) : ℝ :=
    if signAt b i then 1 + v i else 1 - v i
  refine ⟨fun b => ⟨point b, ?_, ?_⟩, ?_⟩
  · intro i
    have h := hsmall i
    unfold point
    split <;> constructor <;> linarith
  · intro i
    unfold point
    split <;> nlinarith [hv i]
  · intro b c h
    have hbc : point b = point c := congrArg Subtype.val h
    funext j
    obtain ⟨⟨i,hi⟩,rfl⟩ := e.surjective j
    have hvp : 0 < v i := Real.sqrt_pos.mpr (mul_pos hδ (mem_filter.mp hi).2)
    have hh := congrFun hbc i
    simp only [point, signAt, dif_pos hi] at hh
    cases hb : b (e ⟨i,hi⟩) <;> cases hc : c (e ⟨i,hi⟩) <;>
      simp only [hb, hc, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> first | rfl | linarith

end «GL».Excess
