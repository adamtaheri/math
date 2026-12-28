import Lens
import Cells

open MeasureTheory Set Metric Real
namespace Equi
noncomputable section

theorem sphereNull (z : ℂ) : volume (sphere (0:ℂ) ‖z‖) = 0 :=
  Measure.addHaar_sphere volume _ _

/-- Unnormalized second radial moment of planar Lebesgue measure on the open unit disc. -/
theorem radialReal : (∫ x in ball (0:ℂ) 1, ‖x‖^2 ∂volume) = π/2 := by
  let f := (Iio (1:ℝ)).indicator (fun r : ℝ => r^2)
  have hf : (fun z : ℂ => f ‖z‖) = (ball (0:ℂ) 1).indicator (fun z => ‖z‖^2) := by
    funext z
    simp [f,Set.indicator,mem_ball]
  have hr : (fun y : ℝ => y ^ (2-1:ℕ) • f y) = (Iio (1:ℝ)).indicator (fun y => y^3) := by
    funext y
    by_cases hy : y < 1 <;> simp [f,Set.indicator,hy]
    ring
  have ha : volume.real (ball (0:ℂ) 1) = π := by
    simp [measureReal_def,Complex.volume_ball,NNReal.pi]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) f
  rw [hf, integral_indicator measurableSet_ball, Complex.finrank_real_complex,
    ha, hr, setIntegral_indicator measurableSet_Iio] at h
  have hc : (∫ y in Ioi (0:ℝ) ∩ Iio 1, y^3) = (1:ℝ)/4 := by
    change (∫ y in Ioo (0:ℝ) 1, y^3) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  rw [hc, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  linarith

theorem radial : (∫⁻ x in ball (0:ℂ) 1, ENNReal.ofReal (‖x‖^2) ∂volume) =
    ENNReal.ofReal (π/2) := by
  have hi : IntegrableOn (fun x : ℂ => ‖x‖^2) (closedBall 0 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set ball_subset_closedBall)
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖), radialReal]

end
end Equi
