import Bridge.Absorb
import Bridge.Equivalence

/-! # The inverse space with extinction defined by hitting zero -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Unrestricted offspring counts, independent descendant populations and
conditioning on hitting zero. The witness is a family of path measures. -/
def GeneralInverse (L : Law I J) (C : I → (I → ℕ) → ℝ) :=
  C ≠ L.counts ∧ ∃ μ : I → Measure (PathSpace I),
    (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, μ i (start i) = 1) ∧ Splits μ ∧
    (∀ i n, (μ i (first n)).toReal = C i n) ∧
    (∀ i, 0 < μ i (populationExtinct I)) ∧
    (∀ i, ProbabilityTheory.cond (μ i) (populationExtinct I) =
      Measure.map (population i) (L.trees i))

theorem conventions (L : Law I J) (C : I → (I → ℕ) → ℝ) :
    GeneralInverse L C ↔ PathInverse L C := by
  unfold GeneralInverse PathInverse
  refine and_congr_right fun _ => exists_congr fun μ => and_congr_right fun hi =>
    and_congr_right fun h0 => and_congr_right fun hs => and_congr_right fun _ => ?_
  letI : ∀ i, IsProbabilityMeasure (μ i) := hi
  have h (i : I) : populationExtinct I =ᵐ[μ i] dies I := extinction_ae μ hs h0 i
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [measure_congr (h i)]
  · rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr (h i),
      Measure.restrict_congr_set (h i)]

variable [Nonempty I] [Nonempty J]

/-- Exact agreement in the original count coordinates. -/
theorem general_iff (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1)
    (C : I → (I → ℕ) → ℝ) : GeneralInverse L C ↔ L.ProcessInverse C :=
  (conventions L C).trans (path_iff L h C)

/-- In particular all inverse-space topology results apply without a support
restriction on the candidate. The homeomorphism preserves every count mass. -/
def general_homeomorph (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    {C // GeneralInverse L C} ≃ₜ {C // L.ProcessInverse C} :=
  (Homeomorph.refl _).subtype (general_iff L h)

end «GL».Unrestricted
