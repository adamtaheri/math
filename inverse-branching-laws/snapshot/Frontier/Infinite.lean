import Frontier.Conditioning
import Frontier.TreeMeasure

/-! # Infinite branching measures and inverse extinction conditioning -/
noncomputable section
namespace «GL».Law
open MeasureTheory Filter Set Topology History
open scoped Classical ENNReal

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {L : Law I J}

theorem exists_branching (δ : I → ℝ) (p : I → (J → I) → ℝ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (h : ∀ i, δ i + ∑ w, p i w = 1) :
    ∃ μ : I → Measure (Infinite I J), ∀ i, BranchingMeasure δ p i (μ i) := by
  apply Classical.axiomOfChoice
  intro i
  exact Tree.exists_measure (parent I J) (fun n => mass δ p n i)
    (fun n => mass_pos δ p hd hp n i) (fun n => total δ p h n i) (parent_mass δ p h i)

theorem exists_original (L : Law I J) :
    ∃ ν : I → Measure (Infinite I J), ∀ i, BranchingMeasure (fun _ => L.b) L.p i (ν i) :=
  exists_branching _ _ (fun _ => L.bpos) L.pos L.prob

theorem original_extinct (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) (i : I)
    {ν : Measure (Infinite I J)} (g : BranchingMeasure (fun _ => L.b) L.p i ν) :
    ν (extinct I J) = 1 := by
  haveI : Nonempty I := ⟨i⟩
  have hh := (tendsto_pi_nhds.mp (L.extinction h) i)
  have he : Tendsto (fun n => ν (diedBy I J n)) atTop (𝓝 (ν (extinct I J))) := by
    rw [extinct_union 0]
    exact tendsto_measure_iUnion_atTop (μ := ν) died_mono
  refine tendsto_nhds_unique he ?_
  have hmass (n : ℕ) : ν (diedBy I J n) =
      ENNReal.ofReal (extinctBy (fun _ => L.b) L.p n i) := by
    unfold diedBy
    rw [Tree.event_measure ν n (fun t => ¬survives n t), extinctBy,
      ENNReal.ofReal_sum_of_nonneg (fun t _ => (mass_pos _ _ (fun _ => L.bpos) L.pos n i t).le)]
    refine Finset.sum_congr ?_ fun t _ => g.2 n t
    ext t
    simp only [Finset.mem_filter]
  simp_rw [hmass,extinctBy_eq]
  have H := (ENNReal.continuous_ofReal.tendsto _).comp hh
  rw [Pi.one_apply, ENNReal.ofReal_one] at H
  exact H

/-- Conditioning for all measurable events of the infinite population trajectory.
Count vectors are labelled. The ordered representation is existential. -/
structure ProcessInverse (L : Law I J) (C : I → (I → ℕ) → ℝ) : Prop where
  different : C ≠ L.counts
  realize : ∃ (δ : I → ℝ) (p : I → (J → I) → ℝ) (μ ν : I → Measure (Infinite I J)),
    C = countMass δ p ∧ (∀ i, 0 < δ i) ∧ (∀ i w, 0 < p i w) ∧
    (∀ i, δ i + ∑ w, p i w = 1) ∧
    (∀ i, BranchingMeasure δ p i (μ i)) ∧
    (∀ i, BranchingMeasure (fun _ => L.b) L.p i (ν i)) ∧
    (∀ i, 0 < μ i (extinct I J)) ∧
    ∀ i, Measure.map (population i) (ProbabilityTheory.cond (μ i) (extinct I J)) =
         Measure.map (population i) (ν i)

theorem CountConjugate.full_conditioning [Nonempty I] [Nonempty J] {C : I → (I → ℕ) → ℝ}
    (H : L.CountConjugate C) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    ∃ (δ : I → ℝ) (p : I → (J → I) → ℝ) (a : I → ℝ) (μ ν : I → Measure (Infinite I J)),
      C = countMass δ p ∧ L.Conjugate δ p a ∧
      (∀ i, BranchingMeasure δ p i (μ i)) ∧
      (∀ i, BranchingMeasure (fun _ => L.b) L.p i (ν i)) ∧
      ∀ i, μ i (extinct I J) = ENNReal.ofReal (a i) ∧ ν i (extinct I J) = 1 ∧
            ProbabilityTheory.cond (μ i) (extinct I J) = ν i := by
  obtain ⟨q,hq,hf,he⟩ := H.represent
  have ht := L.conjugate h hq hf
  obtain ⟨μ,hμ⟩ := exists_branching _ _ ht.death_pos ht.word_pos ht.prob
  obtain ⟨ν,hν⟩ := exists_original L
  exact ⟨_,_,_,μ,ν,he,ht,hμ,hν,fun i =>
    ⟨ht.measure_extinct (hμ i),original_extinct h i (hν i),ht.condition_infinite (hμ i) (hν i)⟩⟩

theorem CountConjugate.toProcess [Nonempty I] [Nonempty J] {C : I → (I → ℕ) → ℝ}
    (H : L.CountConjugate C) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    L.ProcessInverse C := by
  obtain ⟨δ,p,a,μ,ν,he,ht,hμ,hν,hc⟩ := H.full_conditioning h
  refine ⟨H.different,δ,p,μ,ν,he,ht.death_pos,ht.word_pos,ht.prob,hμ,hν,fun i => ?_,fun i => ?_⟩
  · rw [(hc i).1]
    exact ENNReal.ofReal_pos.mpr (ht.interior i).1
  · rw [(hc i).2.2]

end «GL».Law
