import Bridge.Graft

/-! # The tree law as a mixture over the ancestor's reproduction -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical ENNReal

/-- Condition on death at the root or the ordered word of child types.
The subtrees in the latter case have independent branching laws. -/
theorem mixture {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {δ : I → ℝ} {p : I → (J → I) → ℝ} {τ : I → Measure (Infinite I J)}
    (ht : ∀ i, BranchingMeasure δ p i (τ i))
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (hprob : ∀ i, δ i + ∑ w, p i w = 1) (i : I) (A : Set (Infinite I J))
    (hA : MeasurableSet A) :
    τ i A = (if dead I J ∈ A then ENNReal.ofReal (δ i) else 0) +
      ∑ w, ENNReal.ofReal (p i w) * (Measure.pi fun j => τ (w j)) (graft w ⁻¹' A) := by
  haveI (k : I) : IsProbabilityMeasure (τ k) := (ht k).1
  let ν : Measure (Infinite I J) :=
    ENNReal.ofReal (δ i) • Measure.dirac (dead I J) +
      ∑ w, ENNReal.ofReal (p i w) • Measure.map (graft w) (Measure.pi fun j => τ (w j))
  have hν (S : Set (Infinite I J)) (hS : MeasurableSet S) :
      ν S = (if dead I J ∈ S then ENNReal.ofReal (δ i) else 0) +
        ∑ w, ENNReal.ofReal (p i w) * (Measure.pi fun j => τ (w j)) (graft w ⁻¹' S) := by
    simp only [ν, Measure.add_apply, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS, Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero,
      Measure.map_apply (measurable_graft _) hS]
  have hunit : ν Set.univ = 1 := by
    rw [hν _ MeasurableSet.univ]
    simp only [Set.mem_univ, if_true, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => (hp i w).le),
      ← ENNReal.ofReal_add (hd i).le (Finset.sum_nonneg fun w _ => (hp i w).le),
      hprob, ENNReal.ofReal_one]
  suffices hv : BranchingMeasure δ p i ν by
    rw [(ht i).unique hv]
    exact hν _ hA
  refine ⟨⟨hunit⟩, ?_⟩
  intro n t
  cases n with
  | zero =>
    have hu : Tree.cyl (parent I J) 0 t = Set.univ :=
      Set.eq_univ_of_forall fun _ => @Subsingleton.elim Unit _ _ _
    rw [hu, hunit]
    simp [mass, weight]
  | succ r =>
    rw [hν _ (Tree.measurable_cyl _ _ _)]
    change Option ((J → I) × (J → History I J r)) at t
    rcases t with _ | ⟨w, u⟩
    · have he (v : J → I) : graft v ⁻¹' Tree.cyl (parent I J) (r+1) none = ∅ := by
        ext z
        simp [Tree.cyl, level_graft]
      simp only [he, measure_empty, mul_zero, Finset.sum_const_zero, add_zero]
      simp [Tree.cyl, level_dead, mass, weight]
    · have hnone : dead I J ∉ Tree.cyl (parent I J) (r+1) (some (w,u)) := by
        simp [Tree.cyl, level_dead]
      rw [if_neg hnone, zero_add, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
      · have he : graft w ⁻¹' Tree.cyl (parent I J) (r+1) (some (w,u)) =
            Set.univ.pi (fun j => Tree.cyl (parent I J) r (u j)) := by
          ext z
          simp [Tree.cyl, level_graft]
          exact ⟨fun h => congrFun (congrArg Prod.snd (Option.some.inj h)),
            fun h => congrArg (fun t => some (w, t)) (funext h)⟩
        rw [he, Measure.pi_pi]
        change _ = ENNReal.ofReal (p i w * ∏ j, mass δ p r (w j) (u j))
        rw [ENNReal.ofReal_mul (hp i w).le,
          ENNReal.ofReal_prod_of_nonneg (fun j _ => (mass_pos δ p hd hp r (w j) (u j)).le)]
        simp_rw [(ht _).2]
      · intro v _ hv
        have he : graft v ⁻¹' Tree.cyl (parent I J) (r+1) (some (w,u)) = ∅ := by
          ext z
          simp [Tree.cyl, level_graft]
          exact fun h => hv (congrArg Prod.fst (Option.some.inj h))
        rw [he, measure_empty, mul_zero]

end «GL».Unrestricted
