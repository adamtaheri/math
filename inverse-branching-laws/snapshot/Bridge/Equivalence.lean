import Bridge.Branch

/-! # Exact equality of inverse spaces before and after support reduction -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def start (i : I) : Set (PathSpace I) :=
  {z | z 0 = fun k => if i = k then 1 else 0}

theorem start_mass (i : I) (τ : Measure (Infinite I J)) [IsProbabilityMeasure τ]
    : (τ.map (population i)) (start i) = 1 := by
  have hs : MeasurableSet (start i) :=
    (measurable_pi_apply (X := fun _ : ℕ => I → ℕ) 0) (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_population i) hs]
  have h : population (J := J) i ⁻¹' start i = Set.univ := Set.eq_univ_of_forall (fun _ => rfl)
  rw [h,measure_univ]

/-- A candidate on infinite population paths. Its first-generation law is
an arbitrary distribution on vectors of natural numbers. The path law is
required to split as independent offspring processes on every measurable
event. Neither finite support nor a generating-function identity is assumed. -/
def PathInverse (L : Law I J) (C : I → (I → ℕ) → ℝ) :=
  C ≠ L.counts ∧ ∃ μ : I → Measure (PathSpace I),
    (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, μ i (start i) = 1) ∧ Splits μ ∧
    (∀ i n, (μ i (first n)).toReal = C i n) ∧
    (∀ i, 0 < μ i (dies I)) ∧
    (∀ i, ProbabilityTheory.cond (μ i) (dies I) = Measure.map (population i) (L.trees i))

variable [Nonempty I] [Nonempty J]

theorem path_iff (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1)
    (C : I → (I → ℕ) → ℝ) : PathInverse L C ↔ L.ProcessInverse C := by
  constructor
  · rintro ⟨hd,μ,hi,_,hs,hC,hp,hcond⟩
    letI : ∀ i, IsProbabilityMeasure (μ i) := hi
    have he : (fun i n => (μ i (first n)).toReal) = C := funext fun i => funext (hC i)
    rw [← he]
    exact (from_paths L h μ hs hp hcond (he.symm ▸ hd)).1
  intro hc
  have H := (L.count_iff_process h C).mpr hc
  refine ⟨H.different,?_⟩
  obtain ⟨δ, p, a, τ, ν, rfl, ht, hτ, hν, hc⟩ := H.full_conditioning h
  let μ (i : I) := Measure.map (population i) (τ i)
  haveI hμ (i : I) : IsProbabilityMeasure (μ i) := by
    haveI := (hτ i).1
    exact Measure.isProbabilityMeasure_map (measurable_population i).aemeasurable
  have hf (i : I) (n : I → ℕ) : (μ i (first n)).toReal = countMass δ p i n :=
    first_mass (hτ i) ht.death_pos ht.word_pos n
  have he (i : I) : μ i (dies I) = ENNReal.ofReal (a i) := by
    unfold μ
    rw [Measure.map_apply (measurable_population i) measurable_dies, preimage_dies,
      (hc i).1]
  have hcond (i : I) :
      ProbabilityTheory.cond (μ i) (dies I) = Measure.map (population i) (L.trees i) := by
    rw [← (hν i).unique (L.trees_spec i), ← (hc i).2.2]
    ext S hS
    unfold μ
    rw [ProbabilityTheory.cond_apply measurable_dies,
      Measure.map_apply (measurable_population i) measurable_dies,
      Measure.map_apply (measurable_population i) (measurable_dies.inter hS),
      Measure.map_apply (measurable_population i) hS, Set.preimage_inter, preimage_dies,
      ProbabilityTheory.cond_apply extinct_measurable]
  refine ⟨μ,hμ,?_,finite_splits hτ ht.death_pos ht.word_pos ht.prob,hf,?_,hcond⟩
  · intro i
    haveI := (hτ i).1
    exact start_mass i (τ i)
  · intro i
    rw [he]
    exact ENNReal.ofReal_pos.mpr (ht.interior i).1

end «GL».Unrestricted
