import Bridge.Empty
import Bridge.Reorder
import Bridge.Recover
import Bridge.Mixture

/-! # From finite ordered laws to unrestricted population splitting -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {δ : I → ℝ} {p : I → (J → I) → ℝ} {τ : I → Measure (Infinite I J)}

/-- The population of an infinite ordered tree with finite families has the independent first
generation decomposition on every measurable set of entire trajectories. -/
theorem finite_splits (ht : ∀ i, BranchingMeasure δ p i (τ i))
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) (hprob : ∀ i, δ i + ∑ w, p i w = 1) :
    Splits (fun i => (τ i).map (population i)) := by
  let μ (i : I) := (τ i).map (population i)
  haveI ht' (i : I) : IsProbabilityMeasure (τ i) := (ht i).1
  haveI hm (i : I) : IsProbabilityMeasure (μ i) :=
    Measure.isProbabilityMeasure_map (measurable_population _).aemeasurable
  intro i n S hS
  let A := population (J := J) i ⁻¹' first n
  let B := population (J := J) i ⁻¹' (first n ∩ tail ⁻¹' S)
  let P := children μ n (total n ⁻¹' S)
  have hA := measurable_population (J := J) i (measurable_first n)
  have hB := measurable_population (J := J) i ((measurable_first n).inter (measurable_tail hS))
  rw [Measure.map_apply (measurable_population i) ((measurable_first n).inter (measurable_tail hS)),
    Measure.map_apply (measurable_population i) (measurable_first n)]
  change τ i B = τ i A * P
  have hdA : dead I J ∈ A ↔ 0 = n := by
    change population i (dead I J) 1 = n ↔ _
    rw [pop_dead i 0]
  have hdB : dead I J ∈ B ↔ 0 = n ∧ (0 : PathSpace I) ∈ S := by
    have he : tail (population i (dead I J)) = 0 := funext fun r => pop_dead i r
    change (dead I J ∈ A ∧ tail (population i (dead I J)) ∈ S) ↔ _
    rw [hdA, he]
  rw [mixture ht hd hp hprob i B hB,mixture ht hd hp hprob i A hA,
    add_mul,Finset.sum_mul]
  congr 1
  · simp only [hdA,hdB]
    by_cases hn : (0 : I → ℕ) = n
    · subst n
      unfold P
      rw [empty_case]
      by_cases h : (0 : PathSpace I) ∈ S <;> simp [h]
    · simp [hn]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc]
    apply congrArg (ENNReal.ofReal (p i w) * ·)
    have hag (z : J → Infinite I J) : z ∈ graft w ⁻¹' A ↔ Law.count w = n := by
      change population i (graft w z) 1 = n ↔ _
      rw [first_graft]
    have hbg (z : J → Infinite I J) : z ∈ graft w ⁻¹' B ↔
        Law.count w = n ∧ (fun r k => ∑ j, population (w j) (z j) r k) ∈ S := by
      have hu : tail (population i (graft w z)) =
          fun r k => ∑ j, population (w j) (z j) r k := funext fun r => funext (pop_graft i w z r)
      change (z ∈ graft w ⁻¹' A ∧ tail (population i (graft w z)) ∈ S) ↔ _
      rw [hag,hu]
    by_cases hn : Law.count w = n
    · rw [show graft w ⁻¹' A = Set.univ from Set.eq_univ_of_forall fun z => (hag z).mpr hn,
        measure_univ,one_mul]
      rw [show graft w ⁻¹' B =
        (fun z : J → Infinite I J => fun r k => ∑ j, population (w j) (z j) r k) ⁻¹' S
        from Set.ext fun z => (hbg z).trans (and_iff_right hn)]
      unfold P
      rw [reorder τ w S hS,hn]
    · rw [show graft w ⁻¹' A = ∅ from Set.eq_empty_of_forall_notMem fun z hz => hn ((hag z).mp hz),
        show graft w ⁻¹' B = ∅ from Set.eq_empty_of_forall_notMem fun z hz => hn ((hbg z).mp hz).1,
        measure_empty,zero_mul]

end «GL».Unrestricted
