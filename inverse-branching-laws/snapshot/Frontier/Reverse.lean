import Frontier.Paths

/-! # Characterization by conditional distributions of population paths

For an ordered realization, the probability of a path and extinction by a
later time factors through its last population. Applied at depth one, this
recovers the offspring conditioning identity from finite-dimensional events.
-/
noncomputable section
namespace «GL».Law
open Finset Filter Topology
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

namespace History

/-- The population path from one type-`i` ancestor to offspring vector `z`. -/
def firstPath (i : I) (z : I → ℕ) (s : Fin 2) : I → ℕ :=
  if s = 0 then (fun k => if i = k then 1 else 0) else z

omit [Fintype I] in
theorem path_eq_firstPath (i : I) (z : I → ℕ) (t : History I J 1) :
    path 1 i t = firstPath i z ↔ path 1 i t (Fin.last 1) = z := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext s
    refine Fin.cases ?_ (fun j => ?_) s
    · change Option ((J → I) × (J → History I J 0)) at t
      rcases t with _ | ⟨w, t⟩ <;> rfl
    · rw [Subsingleton.elim j 0]
      exact h

variable (δ : I → ℝ) (p : I → (J → I) → ℝ)

theorem pathMass_one (i : I) (z : I → ℕ) :
    pathMass δ p 1 i (firstPath i z) = countMass δ p i z := by
  unfold pathMass
  rw [← generation_one]
  exact sum_congr (filter_congr fun t _ => path_eq_firstPath i z t) fun _ _ => rfl

/-- A path ending with `z (Fin.last n) k` individuals of type `k` requires
extinction of all their independent descendant trees in the next `r` steps. -/
theorem pathJoint_eq (r n : ℕ) (i : I) (z : Fin (n + 1) → I → ℕ) :
    pathJoint δ p r n i z =
      pathMass δ p n i z * ∏ k, (extinctBy δ p r k) ^ z (Fin.last n) k := by
  unfold pathJoint pathMass
  rw [← sum_joint δ p r n i (fun t => path n i t = z), sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [joint_eq, weight_path, (mem_filter.mp ht).2]
  simp_rw [extinctBy_eq]

end History
open History

/-- A distinct count law with an ordered realization whose conditional finite
population paths converge to those of `L`. All probabilities in the condition
are sums over tree histories. The positive extinction limits ensure that the
conditioning events eventually have positive probability. -/
structure PathConjugate (L : Law I J) (C : I → (I → ℕ) → ℝ) : Prop where
  different : C ≠ L.counts
  realization : ∃ (δ : I → ℝ) (p : I → (J → I) → ℝ) (a : I → ℝ),
    C = countMass δ p ∧ (∀ i, 0 ≤ δ i) ∧ (∀ i w, 0 ≤ p i w) ∧
    (∀ i, δ i + ∑ w, p i w = 1) ∧ (∀ i, 0 < a i ∧ a i ≤ 1) ∧
    (∀ i, Tendsto (fun r => extinctBy δ p r i) atTop (𝓝 (a i))) ∧
    ∀ n i z, Tendsto (fun r => pathJoint δ p r n i z / extinctBy δ p (r + n) i)
      atTop (𝓝 (pathMass (fun _ => L.b) L.p n i z))

variable {L : Law I J} {C : I → (I → ℕ) → ℝ}

/-- The reverse implication only uses observations at depth one. -/
theorem PathConjugate.toCount (H : L.PathConjugate C) : L.CountConjugate C := by
  obtain ⟨hdiff, δ, p, a, rfl, hd, hp, hprob, ha, he, hpath⟩ := H
  refine ⟨?_, ?_, hdiff, a, ha, ?_, ?_⟩
  · intro i z
    unfold countMass
    refine add_nonneg ?_ (sum_nonneg fun w _ => hp i w)
    split
    · exact hd i
    · exact le_rfl
  · intro i
    rw [← hprob i, ← countMass_total]
    exact hasSum_sum_of_ne_finset_zero (countMass_outside δ p i)
  · rw [countPGF_countMass]
    exact tendsto_pi_nhds.mpr fun i => by simpa only [extinctBy_eq] using he i
  · intro i z
    have h := hpath 1 i (firstPath i z)
    simp_rw [pathJoint_eq, pathMass_one] at h
    have hprod : Tendsto (fun r => ∏ k, (extinctBy δ p r k) ^ z k)
        atTop (𝓝 (∏ k, a k ^ z k)) :=
      tendsto_finset_prod _ fun k _ => (he k).pow _
    exact tendsto_nhds_unique
      ((tendsto_const_nhds.mul hprod).div ((he i).comp (tendsto_add_atTop_nat 1))
        (ha i).1.ne') h

end «GL».Law
