import Bridge.Setup

/-! # Reading offspring probabilities from the first generation -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal

theorem row {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (L : Law I J) (i : I) (n : I → ℕ) :
    ((Measure.map (population i) (L.trees i)) (first n)).toReal = L.counts i n := by
  rw [Measure.map_apply (measurable_population i) (measurable_first n),
    counts, ← generation_one]
  exact (L.trees_spec i).event_toReal (fun _ => L.bpos) L.pos 1
    (fun t => path 1 i t (Fin.last 1) = n)

theorem sum_row {I : Type} [Fintype I] (μ : Measure (PathSpace I)) [IsProbabilityMeasure μ] :
    HasSum (fun n : I → ℕ => (μ (first n)).toReal) 1 := by
  have hd : Pairwise (fun n m : I → ℕ => Disjoint (first n) (first m)) := by
    intro n m h
    exact Set.disjoint_left.mpr fun Z hn hm => h (Eq.trans (Eq.symm hn) hm)
  have hu : (⋃ n : I → ℕ, first n) = Set.univ :=
    Set.eq_univ_of_forall fun Z => Set.mem_iUnion.mpr ⟨Z 1, rfl⟩
  have hs : ∑' n : I → ℕ, μ (first n) = 1 := by
    rw [← measure_iUnion hd measurable_first, hu, measure_univ]
  have hf : ∑' n : I → ℕ, μ (first n) ≠ ∞ := by
    rw [hs]
    exact ENNReal.one_ne_top
  apply (ENNReal.summable_toReal hf).hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq (f := fun n => μ (first n)) (fun _ => measure_ne_top _ _),
    hs, ENNReal.toReal_one]

end «GL».Unrestricted
