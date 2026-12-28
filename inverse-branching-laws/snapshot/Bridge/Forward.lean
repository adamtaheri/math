import Bridge.Setup

/-! # Realizing a conjugate law on population paths -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype I] in
/-- Once a generation is empty on a coherent tree, all later ones are empty. -/
theorem preimage_dies (i : I) :
    population (J := J) i ⁻¹' dies I = extinct I J := by
  ext ω
  constructor
  · rintro ⟨r, hr⟩
    exact (extinct_iff i ω).mpr ⟨r, hr r le_rfl⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, fun t ht => ?_⟩
    have hd : ¬ survives t (ω.atLevel t) := died_mono ht (show ω ∈ diedBy I J r from hr)
    rw [survives_iff t i] at hd
    simpa [funext_iff, population] using hd

theorem first_mass {δ : I → ℝ} {p : I → (J → I) → ℝ}
    {i : I} {τ : Measure (History.Infinite I J)} (hτ : BranchingMeasure δ p i τ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) (n : I → ℕ) :
    ((Measure.map (population i) τ) (first n)).toReal = countMass δ p i n := by
  rw [Measure.map_apply (measurable_population i) (measurable_first n), ← generation_one]
  exact hτ.event_toReal hd hp 1 (fun t => path 1 i t (Fin.last 1) = n)

end «GL».Unrestricted
