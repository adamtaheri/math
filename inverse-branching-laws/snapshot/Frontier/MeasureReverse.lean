import Frontier.Conditioning

/-! # Recovering the offspring law from conditioning infinite population paths

Equality of the population laws tests every finite path event. Approximating
extinction by finite generations then yields the event limits of
`PathConjugate`, and hence the count-law identity.
-/

noncomputable section
namespace «GL».Law
open MeasureTheory Filter Set Topology History
open scoped Classical ENNReal

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {δ : I → ℝ} {p : I → (J → I) → ℝ} {i : I} {μ : Measure (Infinite I J)}

namespace BranchingMeasure

theorem event_toReal (h : BranchingMeasure δ p i μ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (n : ℕ) (P : History I J n → Prop) [DecidablePred P] :
    (μ {ω | P (ω.atLevel n)}).toReal = ∑ t with P t, mass δ p n i t := by
  rw [Tree.event_measure μ n P]
  simp_rw [h.2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => (mass_pos δ p hd hp _ _ t).le),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun t _ => (mass_pos δ p hd hp _ _ t).le)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter]

theorem tendsto_extinctBy (h : BranchingMeasure δ p i μ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) :
    Tendsto (fun r => extinctBy δ p r i) atTop (𝓝 (μ (extinct I J)).toReal) := by
  haveI := h.1
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (died_mono (I := I) (J := J))
  rw [← show extinct I J = ⋃ r, diedBy I J r from extinct_union 0] at ht
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  change Tendsto (fun r => (μ {ω | ¬survives r (ω.atLevel r)}).toReal) _ _ at hr
  refine hr.congr' (Eventually.of_forall fun r => ?_)
  exact h.event_toReal hd hp r (fun t => ¬survives r t)

/-- The observed count vectors from generation zero through generation `n`. -/
def observation (n : ℕ) (z : Fin (n + 1) → I → ℕ) : Set (ℕ → I → ℕ) :=
  {Z | (fun s : Fin (n + 1) => Z s.val) = z}

omit [DecidableEq I] in
theorem measurable_observation (n : ℕ) (z : Fin (n + 1) → I → ℕ) :
    MeasurableSet (observation n z) := by
  have hm : Measurable (fun Z : ℕ → I → ℕ => fun s : Fin (n + 1) => Z s.val) :=
    measurable_pi_lambda _ fun s => measurable_pi_apply _
  exact hm (measurableSet_singleton z)

omit [Fintype I] in
theorem preimage_observation (i : I) (n : ℕ) (z : Fin (n + 1) → I → ℕ) :
    population (J := J) i ⁻¹' observation n z =
      {ω | path n i (ω.atLevel n) = z} := by
  ext ω
  simp only [mem_preimage, observation, mem_setOf_eq, population_prefix]

theorem tendsto_pathJoint (h : BranchingMeasure δ p i μ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (n : ℕ) (z : Fin (n + 1) → I → ℕ) :
    Tendsto (fun r => pathJoint δ p r n i z) atTop
      (𝓝 (μ (extinct I J ∩ {ω | path n i (ω.atLevel n) = z})).toReal) := by
  haveI := h.1
  let A := {ω : Infinite I J | path n i (ω.atLevel n) = z}
  have hm : Monotone (fun r => diedBy I J (r + n) ∩ A) :=
    fun _ _ e => inter_subset_inter_left _ (died_mono (Nat.add_le_add_right e n))
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [← iUnion_inter, ← extinct_union n] at ht
  have he (r : ℕ) : diedBy I J (r + n) ∩ A =
      {ω : Infinite I J | path n i (restrict r n (ω.atLevel (r + n))) = z ∧
        ¬survives (r + n) (ω.atLevel (r + n))} := by
    ext ω
    simp only [A, diedBy, mem_inter_iff, mem_setOf_eq, restrict_at]
    exact and_comm
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  change Tendsto (fun r => (μ (diedBy I J (r + n) ∩ A)).toReal) _ _ at hr
  refine hr.congr' (Eventually.of_forall fun r => ?_)
  rw [he]
  exact h.event_toReal hd hp (r + n)
    (fun t => path n i (restrict r n t) = z ∧ ¬survives (r + n) t)

/-- On any prescribed finite population path, the finite-horizon Bayes ratios
converge to the mass under the conditioned infinite path law. -/
theorem tendsto_conditional_path (h : BranchingMeasure δ p i μ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) (hpos : 0 < μ (extinct I J))
    (n : ℕ) (z : Fin (n + 1) → I → ℕ) :
    Tendsto (fun r => pathJoint δ p r n i z / extinctBy δ p (r + n) i) atTop
      (𝓝 ((Measure.map (population i) (ProbabilityTheory.cond μ (extinct I J)))
        (observation n z)).toReal) := by
  haveI := h.1
  rw [Measure.map_apply (measurable_population i) (measurable_observation n z),
    preimage_observation, ProbabilityTheory.cond_apply extinct_measurable,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  exact (h.tendsto_pathJoint hd hp n z).div
    ((h.tendsto_extinctBy hd hp).comp (tendsto_add_atTop_nat n))
    (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'

end BranchingMeasure

/-- Equality of the laws of the infinite population sequences under extinction
conditioning forces the count-law identity, even though the observed paths
do not record the ordering of the offspring. -/
theorem measure_to_count (L : Law I J) (δ : I → ℝ) (p : I → (J → I) → ℝ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w) (hprob : ∀ i, δ i + ∑ w, p i w = 1)
    (hdiff : countMass δ p ≠ L.counts)
    (μ ν : I → Measure (Infinite I J))
    (hμ : ∀ i, BranchingMeasure δ p i (μ i))
    (hν : ∀ i, BranchingMeasure (fun _ => L.b) L.p i (ν i))
    (hpos : ∀ i, 0 < μ i (extinct I J))
    (hcond : ∀ i, Measure.map (population i) (ProbabilityTheory.cond (μ i) (extinct I J)) =
      Measure.map (population i) (ν i)) :
    L.CountConjugate (countMass δ p) := by
  apply PathConjugate.toCount
  refine ⟨hdiff, δ, p, fun i => (μ i (extinct I J)).toReal, rfl,
    fun i => (hd i).le, fun i w => (hp i w).le, hprob, ?_,
    fun i => (hμ i).tendsto_extinctBy hd hp, ?_⟩
  · intro i
    haveI := (hμ i).1
    exact ⟨ENNReal.toReal_pos (hpos i).ne' (measure_ne_top _ _),
      measureReal_le_one (μ := μ i) (s := extinct I J)⟩
  · intro n i z
    have ht := (hμ i).tendsto_conditional_path hd hp (hpos i) n z
    rw [hcond i, Measure.map_apply (measurable_population i)
      (BranchingMeasure.measurable_observation n z), BranchingMeasure.preimage_observation,
      (hν i).event_toReal (fun _ => L.bpos) L.pos n (fun t => path n i t = z)] at ht
    exact ht

end «GL».Law
