import OneRiesz
import Comparison

/-! Planar Steiner symmetrization and its action on three-set sums. -/
open MeasureTheory Metric Set
noncomputable section
namespace Steiner

def frame (u : ℂ) (p : ℝ × ℝ) : ℂ := u * ((p.1:ℂ) + (p.2:ℂ)*Complex.I)

def slice (u : ℂ) (A : Set ℂ) (x : ℝ) : Set ℝ := {y | frame u (x,y) ∈ A}

def symm (u : ℂ) (A : Set ℂ) :=
  {z | (z/u).im ∈ center (volume.real (slice u A (z/u).re))}

theorem frame_div {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    frame u (x,y) / u = (x:ℂ) + (y:ℂ)*Complex.I :=
  mul_div_cancel_left₀ _ (norm_pos_iff.mp (by rw [hu]; norm_num))

theorem slice_symm {u : ℂ} (hu : ‖u‖ = 1) (A : Set ℂ) (x : ℝ) :
    slice u (symm u A) x = center (volume.real (slice u A x)) := by
  ext y
  simp [slice,symm,frame_div hu]

theorem measurable_frame (u : ℂ) : Measurable (frame u) := by
  unfold frame
  fun_prop

theorem measurable_slice (u : ℂ) {A : Set ℂ} (ha : MeasurableSet A) (x : ℝ) :
    MeasurableSet (slice u A x) :=
  (ha.preimage (measurable_frame u)).preimage (measurable_prodMk_left (x:=x))

theorem measurable_lengths (u : ℂ) {A : Set ℂ} (ha : MeasurableSet A) :
    Measurable (fun x => volume.real (slice u A x)) := by
  have h : Measurable (fun x => volume (slice u A x)) :=
    measurable_measure_prodMk_left (ha.preimage (measurable_frame u))
  exact h.ennreal_toReal

theorem measurable_symm (u : ℂ) {A : Set ℂ} (ha : MeasurableSet A) :
    MeasurableSet (symm u A) := by
  have r : Measurable (fun z : ℂ => (z/u).re) := by fun_prop
  have i : Measurable (fun z : ℂ => (z/u).im) := by fun_prop
  have h : Measurable (fun z : ℂ => volume.real (slice u A (z/u).re) / 2) :=
    ((measurable_lengths u ha).comp r).div_const 2
  exact (measurableSet_lt h.neg i).inter (measurableSet_lt i h)

theorem frame_preserving {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (frame u) volume volume := by
  have det : LinearMap.det (LinearMap.mulLeft ℝ u) = 1 := by
    have h : LinearMap.det (LinearMap.mulLeft ℝ u) = ‖u‖^2 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two,Complex.sq_norm,
        Complex.normSq_apply]
      simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI]
    simpa [hu] using h
  have rot : MeasurePreserving (LinearMap.mulLeft ℝ u) volume volume := by
    refine ⟨(LinearMap.mulLeft ℝ u).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (ne_zero_of_eq_one det),det]
    simp
  have eq : frame u = (LinearMap.mulLeft ℝ u) ∘ Complex.measurableEquivRealProd.symm := by
    funext p
    change u * _ = u * Complex.measurableEquivRealProd.symm p
    congr 1
    apply Complex.ext <;> simp
  rw [eq]
  exact rot.comp Complex.volume_preserving_equiv_real_prod.symm

theorem area_slices {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} (ha : MeasurableSet A) :
    volume A = ∫⁻ x, volume (slice u A x) := by
  rw [← (frame_preserving hu).measure_preimage ha.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_apply (ha.preimage (measurable_frame u))]
  rfl

theorem slice_subset {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} {R : ℝ}
    (h : A ⊆ closedBall 0 R) (x : ℝ) : slice u A x ⊆ closedBall 0 R := by
  intro y hy
  have hxy : frame u (x,y) ∈ closedBall 0 R := h hy
  rw [mem_closedBall,dist_zero_right,frame,norm_mul,hu,one_mul] at hxy
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  have le := Complex.abs_im_le_norm ((x:ℂ) + (y:ℂ)*Complex.I)
  simpa using le.trans hxy

/-- Rearrange the coordinates of two planar points so that the outer
variables occupy the first pair and the two slice variables the second. -/
private def exchange (p : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem exchange_preserving : MeasurePreserving exchange volume volume := by
  have assoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
    volume_preserving_prodAssoc
  have assoc' : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × (ℝ × ℝ)) :=
    volume_preserving_prodAssoc
  have sw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have ident := MeasurePreserving.id (volume : Measure ℝ)
  have middle := assoc.comp ((sw.prod ident).comp assoc.symm)
  exact assoc'.symm.comp ((ident.prod middle).comp assoc')

private def pairFrame (u : ℂ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ :=
  (frame u (p.1.1,p.2.1),frame u (p.1.2,p.2.2))

private theorem pairFrame_preserving {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (pairFrame u) volume volume :=
  ((frame_preserving hu).prod (frame_preserving hu)).comp exchange_preserving

theorem measurable_sums {A B C : Set ℂ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C) : MeasurableSet (sums A B C) :=
  (ha.preimage measurable_fst).inter ((hb.preimage measurable_snd).inter
    (hc.preimage (measurable_fst.add measurable_snd)))

private theorem sums_section (u : ℂ) (A B C : Set ℂ) (x : ℝ × ℝ) :
    Prod.mk x ⁻¹' (pairFrame u ⁻¹' sums A B C) =
      sums (slice u A x.1) (slice u B x.2) (slice u C (x.1+x.2)) := by
  ext y
  have eq : frame u (x.1,y.1) + frame u (x.2,y.2) = frame u (x.1+x.2,y.1+y.2) := by
    simp only [frame,Complex.ofReal_add]
    ring
  simp only [mem_preimage,sums,mem_setOf_eq,pairFrame,slice,eq]

theorem sums_slices {u : ℂ} (hu : ‖u‖ = 1) {A B C : Set ℂ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    volume (sums A B C) = ∫⁻ x : ℝ × ℝ,
      volume (sums (slice u A x.1) (slice u B x.2) (slice u C (x.1+x.2))) := by
  have meas := measurable_sums ha hb hc
  have mp := pairFrame_preserving hu
  rw [← mp.measure_preimage meas.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_apply (meas.preimage mp.measurable)]
  simp_rw [sums_section]

/-- A bounded set has finite length in every slice in every unit frame. -/
theorem finite_slice {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} {R : ℝ}
    (h : A ⊆ closedBall 0 R) (x : ℝ) : volume (slice u A x) ≠ ⊤ :=
  measure_ne_top_of_subset (slice_subset hu h x) measure_closedBall_lt_top.ne

/-- For each fixed outer pair the inner pair ranges over the one-dimensional
sum condition. Its target slice is at the sum of the outer coordinates. -/
theorem sums_symm {u : ℂ} (hu : ‖u‖ = 1) {A B C : Set ℂ} {R : ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (a : A ⊆ closedBall 0 R) (b : B ⊆ closedBall 0 R) (c : C ⊆ closedBall 0 R) :
    volume (sums A B C) ≤ volume (sums (symm u A) (symm u B) (symm u C)) := by
  rw [sums_slices hu ha hb hc, sums_slices hu (measurable_symm u ha)
    (measurable_symm u hb) (measurable_symm u hc)]
  apply lintegral_mono
  intro x
  simp only [slice_symm hu]
  exact oneRiesz (measurable_slice u ha _) (measurable_slice u hb _) (measurable_slice u hc _)
    (finite_slice hu a _) (finite_slice hu b _) (finite_slice hu c _)

#print axioms area_slices
#print axioms sums_slices
#print axioms sums_symm
end Steiner
