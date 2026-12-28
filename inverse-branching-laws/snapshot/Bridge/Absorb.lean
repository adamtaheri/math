import Bridge.Equivalence

/-! # Absorption at zero under the splitting law -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At every fixed time a zero population remains zero almost surely.
For the induction step, a zero sum forces each child's population to vanish. -/
theorem zero_step_ae (μ : I → Measure (PathSpace I)) [∀ i, IsProbabilityMeasure (μ i)]
    (hs : Splits μ) (h0 : ∀ i, μ i (start i) = 1) (i : I) (t : ℕ) :
    ∀ᵐ z ∂μ i, z t = 0 → z (t + 1) = 0 := by
  induction t generalizing i with
  | zero =>
    have hm : MeasurableSet (start i) :=
      (measurable_pi_apply (X := fun _ : ℕ => I → ℕ) 0) (measurableSet_singleton _)
    have h : ∀ᵐ z ∂μ i, z ∈ start i := mem_ae_iff.mpr ((prob_compl_eq_zero_iff hm).mpr (h0 i))
    filter_upwards [h] with z hz
    intro he
    change z 0 = fun k => if i = k then 1 else 0 at hz
    have hi := congrFun (he.symm.trans hz) i
    simp at hi
  | succ t ih =>
    let S : Set (PathSpace I) := {z | ¬(z t = 0 → z (t + 1) = 0)}
    have hm (u : ℕ) : MeasurableSet {z : PathSpace I | z u = 0} :=
      (measurable_pi_apply (X := fun _ : ℕ => I → ℕ) u) (measurableSet_singleton 0)
    have hS : MeasurableSet S := by
      simp only [S, Classical.not_imp, Set.setOf_and]
      exact (hm t).inter (hm (t + 1)).compl
    rw [ae_iff]
    change μ i (tail ⁻¹' S) = 0
    refine measure_mono_null (t := ⋃ n, first n ∩ tail ⁻¹' S)
      (fun z hz => Set.mem_iUnion.mpr ⟨z 1, rfl, hz⟩) (measure_iUnion_null fun n => ?_)
    rw [hs i n S hS]
    suffices children μ n (total n ⁻¹' S) = 0 by rw [this, mul_zero]
    have hall : ∀ᵐ z ∂children μ n, ∀ c, z c t = 0 → z c (t + 1) = 0 := by
      refine ae_all_iff.mpr fun c => ?_
      exact (Measure.tendsto_eval_ae_ae (μ := fun d : Child n => μ d.1)
        (i := c)).eventually (ih c.1)
    suffices ∀ᵐ z ∂children μ n, total n z t = 0 → total n z (t + 1) = 0 from
      ae_iff.mp this
    filter_upwards [hall] with z hz
    intro he
    have hz0 (c : Child n) : z c t = 0 := by
      funext k
      have hsum : ∑ d, z d t k = 0 := congrFun he k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum c
        (Finset.mem_univ c)
    funext k
    exact Finset.sum_eq_zero fun c _ => congrFun (hz c (hz0 c)) k

/-- A path hits zero exactly when it eventually remains zero, almost surely. -/
theorem extinction_ae (μ : I → Measure (PathSpace I)) [∀ i, IsProbabilityMeasure (μ i)]
    (hs : Splits μ) (h0 : ∀ i, μ i (start i) = 1) (i : I) :
    Law.History.populationExtinct I =ᵐ[μ i] dies I := by
  have h : ∀ᵐ z ∂μ i, ∀ t, z t = 0 → z (t + 1) = 0 :=
    ae_all_iff.mpr (zero_step_ae μ hs h0 i)
  filter_upwards [h] with z hz
  apply propext
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, Nat.le_induction hr (fun t _ => hz t)⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr r le_rfl⟩

end «GL».Unrestricted
