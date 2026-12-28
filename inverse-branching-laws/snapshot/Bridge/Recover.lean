import Bridge.Tilt
import Bridge.ReadRow
import Bridge.SplitEvent
import Bridge.Forward

/-! # A support-free converse on the space of infinite population paths -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- The first population under a probability law on paths has no imposed
bound. Each individual in that population starts an independent path of
its type, and the observed tail is their pointwise sum. This formulation
also holds for first populations of probability zero. -/
def Splits (μ : I → Measure (PathSpace I)) :=
  ∀ (i : I) (n : I → ℕ) (S : Set (PathSpace I)), MeasurableSet S →
    μ i (first n ∩ tail ⁻¹' S) = μ i (first n) * children μ n (total n ⁻¹' S)

/-- A candidate is tested with its actual path measures. Only the split
identity for the single event of permanent extinction is needed here. -/
def Test (L : Law I J) (C : I → (I → ℕ) → ℝ) :=
  C ≠ L.counts ∧ ∃ μ : I → Measure (PathSpace I),
    (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i n, (μ i (first n)).toReal = C i n) ∧
    (∀ i, 0 < μ i (dies I)) ∧
    (∀ i, ProbabilityTheory.cond (μ i) (dies I) = Measure.map (population i) (L.trees i)) ∧
    ∀ (i : I) (n : I → ℕ), μ i (dies I ∩ first n) =
      μ i (first n) * ∏ k, (μ k (dies I)) ^ n k

variable [Nonempty I] [Nonempty J]

theorem recover {L : Law I J} {C : I → (I → ℕ) → ℝ}
    (h : (Fintype.card J : ℝ) * (1-L.b) < 1) (hc : Test L C) :
    L.CountConjugate C := by
  obtain ⟨hdiff, μ, hi, hC, hp, hcond, hE⟩ := hc
  letI : ∀ i, IsProbabilityMeasure (μ i) := hi
  let a (i : I) := (μ i (dies I)).toReal
  have ha (i : I) : 0 < a i ∧ a i ≤ 1 := by
    exact ⟨ENNReal.toReal_pos (hp i).ne' (measure_ne_top _ _),
      by simpa [a] using ENNReal.toReal_mono ENNReal.one_ne_top (show μ i (dies I) ≤ 1 by simpa using measure_mono (μ := μ i) (Set.subset_univ (dies I)))⟩
  have hprob (i : I) : HasSum (C i) 1 := by
    rw [← funext (hC i)]
    exact sum_row (μ i)
  have he (i : I) (n : I → ℕ) : C i n * (∏ k, a k ^ n k) / a i = L.counts i n := by
    rw [← row L i n, ← hcond, ProbabilityTheory.cond_apply measurable_dies,
      hE, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_prod, hC]
    simp only [a, ENNReal.toReal_pow, div_eq_mul_inv, mul_comm]
  obtain ⟨q,hq,hf,hr⟩ := represent_from_identity hprob hdiff a ha he
  rw [hr]
  exact (L.conjugate h hq hf).toCount

/-- A universal converse. No finite support, common offspring size, positivity
of individual words or convergence of generating functions is assumed for μ. -/
theorem from_paths (L : Law I J) (h : (Fintype.card J : ℝ) * (1-L.b) < 1)
    (μ : I → Measure (PathSpace I)) [∀ i, IsProbabilityMeasure (μ i)]
    (hs : Splits μ) (hp : ∀ i, 0 < μ i (dies I))
    (hcond : ∀ i, ProbabilityTheory.cond (μ i) (dies I) =
      Measure.map (population i) (L.trees i))
    (hdiff : (fun i n => (μ i (first n)).toReal) ≠ L.counts) :
    L.ProcessInverse (fun i n => (μ i (first n)).toReal) ∧
    ∃ q : I → ℝ, (∀ i, 1 < q i) ∧ L.pgf q = q ∧
      (fun i n => (μ i (first n)).toReal) = countMass (L.death q) (L.wordMass q) := by
  have hr := recover h (C := fun i n => (μ i (first n)).toReal)
    ⟨hdiff,μ,fun _ => inferInstance,fun _ _ => rfl,hp,hcond,fun i n => joint μ i n (hs i n)⟩
  exact ⟨(L.count_iff_process h _).mp hr,hr.represent⟩

end «GL».Unrestricted
