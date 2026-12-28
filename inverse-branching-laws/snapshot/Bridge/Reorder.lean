import Bridge.Setup

/-! # Reindexing ordered offspring by type -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
theorem measurable_total (n : I → ℕ) : Measurable (total n) := by
  unfold total
  refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun i => ?_
  refine Finset.measurable_sum _ fun c _ => ?_
  fun_prop

/-- Label every position by its type and its number within that type. -/
private def labels (w : J → I) : J ≃ Child (Law.count w) :=
  (Equiv.sigmaFiberEquiv w).symm.trans <| Equiv.sigmaCongrRight fun i =>
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype, Law.count])

/-- The law of the summed child populations depends on an ordered offspring
vector only through the number of children of each type. -/
theorem reorder (τ : I → Measure (Infinite I J)) [∀ i, IsProbabilityMeasure (τ i)]
    (w : J → I) (S : Set (PathSpace I)) (hS : MeasurableSet S) :
    (Measure.pi fun j => τ (w j))
      ((fun z : J → Infinite I J => fun r i => ∑ j, population (w j) (z j) r i) ⁻¹' S) =
    children (fun i => (τ i).map (population i)) (Law.count w)
      (total (Law.count w) ⁻¹' S) := by
  let e := labels w
  let ν : Child (Law.count w) → Measure (PathSpace I) :=
    fun c => (τ c.1).map (population c.1)
  have hp := (measurePreserving_piCongrLeft ν e).comp
    (measurePreserving_pi (fun j => τ (w j)) (fun j => ν (e j))
      (f := fun j => population (w j)) fun j => ⟨measurable_population _, rfl⟩)
  have he (z : J → PathSpace I) :
      (fun r i => ∑ j, z j r i) =
        total (Law.count w) (MeasurableEquiv.piCongrLeft (fun _ => PathSpace I) e z) := by
    funext r i
    unfold total
    rw [← e.sum_comp]
    simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  have h := hp.measure_preimage ((measurable_total _ hS).nullMeasurableSet)
  rw [← Set.preimage_comp] at h
  simp only [Function.comp_def, ← he] at h
  exact h

end «GL».Unrestricted
