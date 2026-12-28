import EqDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Set Metric Real
namespace Equi
noncomputable section

private def lensCap (s : Set ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' regionBetween (-slice) slice s

private lemma lensCapMem {s : Set ℝ} {w : ℂ} :
    w ∈ lensCap s ↔ w.re ∈ s ∧ ‖w‖ < 1 := by
  change (w.re ∈ s ∧ -slice w.re < w.im ∧ w.im < slice w.re) ↔ _
  rw [← abs_lt, slice, Real.lt_sqrt (abs_nonneg _), sq_abs]
  have h : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,by nlinarith⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hx,by nlinarith [norm_nonneg w]⟩

private lemma lensSliceCont : Continuous slice := by unfold slice; fun_prop

private lemma lensCapMeasurable {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (lensCap s) :=
  (measurableSet_regionBetween lensSliceCont.neg.measurable
    lensSliceCont.measurable hs).preimage Complex.measurableEquivRealProd.measurable

private lemma lensCapVolume {s : Set ℝ} (hs : MeasurableSet s)
    (hint : IntegrableOn slice s volume) :
    volume (lensCap s) = ENNReal.ofReal (2 * ∫ x in s, slice x) := by
  rw [lensCap, Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (volume.prod volume) (regionBetween (-slice) slice s) = _
  rw [volume_regionBetween_eq_integral hint.neg hint hs
    (fun x _ => neg_le_self (Real.sqrt_nonneg _))]
  have ident : slice - -slice = fun x => 2 * slice x := by
    ext x
    simp [two_mul]
  rw [ident, integral_const_mul]

private lemma lensSliceIntegral :
    (∫ x in Ioc (1/2:ℝ) 1, slice x) = (π/3-Real.sqrt 3/4)/2 := by
  have t := diskIntegral (π/3) (by positivity) (by linarith [pi_pos])
  rw [cos_pi_div_three, sin_pi_div_three, intervalIntegral.integral_of_le (by norm_num)] at t
  linarith

private lemma lensReflected {w : ℂ} (hx : (1/2:ℝ) ≤ w.re) (hw : ‖w‖ < 1) :
    ‖1 - w‖ < 1 := by
  have a : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have b : ‖1 - w‖ ^ 2 = (1-w.re)*(1-w.re) + (-w.im)*(-w.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  nlinarith [norm_nonneg w]

private lemma lensSplit : ball (0:ℂ) 1 ∩ ball (1:ℂ) 1 =
    lensCap (Icc (1/2) 1) ∪ (fun w : ℂ => 1-w) ⁻¹' lensCap (Ioc (1/2) 1) := by
  ext w
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
    norm_sub_rev w (1:ℂ), Set.mem_union, Set.mem_preimage, lensCapMem, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨hw,hu⟩
    by_cases p : (1/2:ℝ) ≤ w.re
    · exact .inl ⟨⟨p,(Complex.re_le_norm w).trans hw.le⟩,hw⟩
    · exact .inr ⟨⟨by rw [Complex.sub_re, Complex.one_re]; linarith,
        (Complex.re_le_norm _).trans hu.le⟩,hu⟩
  · rintro (⟨⟨hx,_⟩,hw⟩|⟨⟨hx,_⟩,hw⟩)
    · exact ⟨hw,lensReflected hx hw⟩
    · exact ⟨by simpa using lensReflected hx.le hw,hw⟩

private lemma lensDisjoint : Disjoint (lensCap (Icc (1/2) 1))
    ((fun w : ℂ => 1-w) ⁻¹' lensCap (Ioc (1/2) 1)) := by
  refine Set.disjoint_left.mpr ?_
  intro w h k
  have hx := (lensCapMem.mp h).1.1
  have hy := ((lensCapMem (w := 1-w) (s := Ioc (1/2) 1)).mp k).1.1
  rw [Complex.sub_re, Complex.one_re] at hy
  linarith

private lemma lensHalfPos : 0 ≤ π/3 - Real.sqrt 3/4 := by
  have h : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.pi_gt_three]

private lemma lensUnitVolume :
    volume (ball (0:ℂ) 1 ∩ ball (1:ℂ) 1) = ENNReal.ofReal (2/3 * π - Real.sqrt 3/2) := by
  have h := Measure.measurePreserving_sub_left (volume : Measure ℂ) (1 : ℂ)
  have hm := lensCapMeasurable (s := Ioc (1/2) 1) measurableSet_Ioc
  rw [lensSplit, measure_union lensDisjoint (hm.preimage h.measurable),
    h.measure_preimage hm.nullMeasurableSet,
    lensCapVolume measurableSet_Icc lensSliceCont.integrableOn_Icc,
    lensCapVolume measurableSet_Ioc lensSliceCont.integrableOn_Ioc,
    integral_Icc_eq_integral_Ioc, lensSliceIntegral, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    ← ENNReal.ofReal_add lensHalfPos lensHalfPos]
  congr 1
  ring

private lemma lensDet (z : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ z) = ‖z‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
    Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

private lemma lensImage {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ = R) :
    (LinearMap.mulLeft ℝ z) '' (ball (0:ℂ) 1 ∩ ball 1 1) = ball 0 R ∩ ball z R := by
  have nz : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact hR)
  have lt (r : ℝ) : R*r < R ↔ r < 1 := by
    simpa using (mul_lt_mul_iff_right₀ hR (b := r) (c := 1))
  have test (w : ℂ) : z*w ∈ ball (0:ℂ) R ∩ ball z R ↔ w ∈ ball 0 1 ∩ ball 1 1 := by
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [show z*w-z = z*(w-1) by ring, norm_mul, norm_mul, hz, lt, lt]
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (test w).2 hw
  · intro hy
    have e : z*(y/z) = y := mul_div_cancel₀ _ nz
    exact ⟨y/z, (test _).1 (by rw [e]; exact hy), e⟩

/-- Area of the overlap of two open discs whose centres are one radius apart. -/
theorem lensArea {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ = R) :
    volume.real (ball (0:ℂ) R ∩ ball z R) = (2/3 * π - Real.sqrt 3/2) * R^2 := by
  have c : 0 ≤ 2/3 * π - Real.sqrt 3/2 := by linarith [lensHalfPos]
  rw [measureReal_def, ← lensImage hR hz, Measure.addHaar_image_linearMap, lensDet, hz,
    abs_of_nonneg (sq_nonneg R), lensUnitVolume, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg R), ENNReal.toReal_ofReal c, mul_comm]

theorem lensLower {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ = R) :
    volume.real (ball (0:ℂ) R ∩ ball z R) ≥ (2/3 * π - Real.sqrt 3/2) * R^2 :=
  (lensArea hR hz).ge

end
end Equi
