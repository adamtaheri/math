import EqLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Finset Real Filter
noncomputable section
namespace Equi

def slice (x : ℝ) := √(1-x^2)
def comparison : ℝ := 3 * (∫ x in (1/2:ℝ)..1, slice x) / (∫ x in (-1:ℝ)..1, slice x)

lemma diskIntegral (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ π) :
    (∫ x in cos a..1, slice x) = (a-sin a * cos a)/2 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=a)
    (f:=cos) (f':=fun x => -sin x) (g:=slice)
    (fun x _ => hasDerivAt_cos x) (by fun_prop) (by unfold slice; fun_prop)
  have eq : (∫ x in (0:ℝ)..a, (slice ∘ cos) x * -sin x) =
      ∫ x in (0:ℝ)..a, -(sin x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have pos := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hb)
    have st : 1 - cos x ^ 2 = sin x ^ 2 := by linarith [sin_sq_add_cos_sq x]
    simp only [Function.comp_apply,slice,st,Real.sqrt_sq pos]
    ring
  rw [eq,intervalIntegral.integral_neg,integral_sin_sq,sin_zero,cos_zero] at h
  rw [intervalIntegral.integral_symm]
  linarith

theorem capValue : comparison = beta := by
  have h := diskIntegral (π/3) (by positivity) (by linarith [pi_pos])
  have g := diskIntegral π pi_pos.le le_rfl
  rw [cos_pi_div_three,sin_pi_div_three] at h
  rw [cos_pi,sin_pi] at g
  unfold comparison beta
  rw [h,g]
  field_simp
  ring

-- The slice-integral input, proved via caps_of_tiles and tile_comparison in the final development.
def ShaoCaps : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A B C : Finset ℂ,
    0 < A.card → A.card = C.card → B.card = C.card →
    comparison * C.card^2 + e * (↑(A ∪ B ∪ C).card:ℝ)^2 < (triples A B C).card →
    ∃ L : Pair, L.1 ≠ 0 ∧ d * (A ∪ B ∪ C).card ≤ (Sq.cap (A ∪ B ∪ C) L : ℝ)

theorem conjectureOne (shao : ShaoCaps) (disk : DiskLower) :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) := by
  apply equilateralLimit _ disk
  simpa only [ShaoLine,ShaoCaps,capValue] using shao
end Equi
