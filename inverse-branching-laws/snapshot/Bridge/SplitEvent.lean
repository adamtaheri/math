import Bridge.Setup

/-! # Extinction and the first generation -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory
open scoped Classical ENNReal
variable {I : Type} [Fintype I]

/-- A finite family of populations dies out together exactly when every
population dies out. The supremum also gives a cutoff for an empty family. -/
theorem total_preimage_dies (n : I → ℕ) :
    total n ⁻¹' dies I = Set.univ.pi (fun _ : Child n => dies I) := by
  ext z
  rw [Set.mem_preimage, Set.mem_univ_pi]
  constructor
  · rintro ⟨r, hr⟩ c
    refine ⟨r, fun t ht => ?_⟩
    funext i
    have hz : ∑ d, z d t i = 0 := congrFun (hr t ht) i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz c
      (Finset.mem_univ c)
  · intro h
    change ∀ c, ∃ r, ∀ t, r ≤ t → z c t = 0 at h
    choose r hr using h
    refine ⟨Finset.univ.sup r, fun t ht => ?_⟩
    funext i
    exact Finset.sum_eq_zero fun c hc =>
      congrFun (hr c t ((Finset.le_sup hc).trans ht)) i

/-- Under the splitting law at a fixed first generation, its joint probability
with eventual extinction factors over the children of each type. -/
theorem joint (μ : I → Measure (PathSpace I)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) (n : I → ℕ)
    (hs : ∀ S : Set (PathSpace I), MeasurableSet S →
      μ i (first n ∩ tail ⁻¹' S) = μ i (first n) * children μ n (total n ⁻¹' S)) :
    μ i (dies I ∩ first n) = μ i (first n) * ∏ k, (μ k (dies I)) ^ n k := by
  have he : dies I ∩ first n = first n ∩ tail ⁻¹' dies I := by
    rw [Set.inter_comm]
    exact congrArg (fun S => first n ∩ S) (Set.ext dies_tail)
  rw [he, hs _ measurable_dies, total_preimage_dies, children, Measure.pi_pi,
    Fintype.prod_sigma]
  simp

end «GL».Unrestricted
