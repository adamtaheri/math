import Bridge.Setup

noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem measurable_tail : Measurable (tail (I := I)) :=
  measurable_pi_lambda _ (fun t => measurable_pi_apply (t+1))

theorem empty_case (μ : I → Measure (PathSpace I)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Set (PathSpace I)) :
    children μ 0 (total 0 ⁻¹' S) = if (0 : PathSpace I) ∈ S then 1 else 0 := by
  haveI : IsEmpty (Child (0 : I → ℕ)) := ⟨by
    rintro ⟨i,t⟩
    exact Fin.elim0 t⟩
  have ht (z : Child (0 : I → ℕ) → PathSpace I) : total 0 z = 0 := by
    funext r i
    simp [total]
  by_cases h : (0 : PathSpace I) ∈ S
  · rw [if_pos h,show (total (0 : I → ℕ) ⁻¹' S) = Set.univ from
      Set.eq_univ_of_forall fun z => by rw [Set.mem_preimage, ht]; exact h]
    unfold children
    exact measure_univ
  · rw [if_neg h,show (total (0 : I → ℕ) ⁻¹' S) = ∅ from
      Set.eq_empty_of_forall_notMem fun z => by rw [Set.mem_preimage, ht]; exact h,measure_empty]

end «GL».Unrestricted
