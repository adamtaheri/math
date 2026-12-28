import Frontier.Cylinder
import Frontier.HistoryTree

/-! # Extinction conditioning on the sigma algebra of infinite trees -/
noncomputable section
namespace «GL».Law
open MeasureTheory Filter Set Topology History
open scoped Classical ENNReal

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- The probability of each cylinder is the product of the reproduction masses. -/
def BranchingMeasure (δ : I → ℝ) (p : I → (J → I) → ℝ) (i : I)
    (μ : Measure (Infinite I J)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n t,
    μ (Tree.cyl (parent I J) n t) = ENNReal.ofReal (mass δ p n i t)

def diedBy (I J : Type) (k : ℕ) : Set (Infinite I J) :=
  {ω | ¬ survives k (ω.atLevel k)}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem died_mono : Monotone (diedBy I J) := by
  intro n m h ω hn hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h
  apply hn
  rw [← restrict_at ω r n]
  exact survives_restrict r n _ hm

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem extinct_union (n : ℕ) :
    extinct I J = ⋃ r, diedBy I J (r+n) := by
  ext ω
  constructor
  · rintro ⟨m,hm⟩
    exact mem_iUnion.mpr ⟨m,died_mono (Nat.le_add_right m n) hm⟩
  · intro h
    obtain ⟨r,hr⟩ := mem_iUnion.mp h
    exact ⟨_,hr⟩

theorem extinct_measurable : MeasurableSet (extinct I J) := by
  rw [extinct_union 0]
  exact MeasurableSet.iUnion fun n => Tree.event_measurable (π := parent I J) (n+0)
    (fun t => ¬survives (n+0) t)

variable {L : Law I J} {δ a : I → ℝ} {p : I → (J → I) → ℝ}
  {i : I} {μ ν : Measure (Infinite I J)}

omit [Fintype I] [DecidableEq I] in
theorem BranchingMeasure.unique (h : BranchingMeasure δ p i μ)
    (g : BranchingMeasure δ p i ν) : μ = ν := by
  haveI := h.1
  refine Tree.ext_cyl (() : History I J 0) (fun v => ?_) fun n t =>
    (h.2 n t).trans (g.2 n t).symm
  exact @Subsingleton.elim Unit _ _ _

theorem BranchingMeasure.joint_at (h : BranchingMeasure δ p i μ)
    (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (r n : ℕ) (u : History I J n) :
    μ (diedBy I J (r+n) ∩ Tree.cyl (parent I J) n u) =
      ENNReal.ofReal (joint δ p r n i u) := by
  have he : diedBy I J (r+n) ∩ Tree.cyl (parent I J) n u =
      {ω : Infinite I J | restrict r n (ω.atLevel (r+n)) = u ∧
        ¬ survives (r+n) (ω.atLevel (r+n))} := by
    ext ω
    simp only [diedBy, mem_inter_iff, mem_setOf_eq, Tree.cyl, restrict_at]
    exact and_comm
  rw [he, Tree.event_measure μ (r+n) (fun t => restrict r n t = u ∧ ¬ survives (r+n) t),
      joint, ENNReal.ofReal_sum_of_nonneg (fun t _ => (mass_pos δ p hd hp _ _ t).le)]
  refine Finset.sum_congr ?_ fun t _ => h.2 _ t
  ext t
  simp only [Finset.mem_filter]


theorem Conjugate.cylinder_extinction (H : L.Conjugate δ p a)
    (h : BranchingMeasure δ p i μ) (n : ℕ) (u : History I J n) :
    μ (extinct I J ∩ Tree.cyl (parent I J) n u) =
      ENNReal.ofReal (mass (fun _ => L.b) L.p n i u * a i) := by
  let s (r : ℕ) := diedBy I J (r+n) ∩ Tree.cyl (parent I J) n u
  have hm : Monotone s := fun _ _ he =>
    inter_subset_inter_left _ (died_mono (Nat.add_le_add_right he n))
  have hu : (⋃ r, s r) = extinct I J ∩ Tree.cyl (parent I J) n u := by
    rw [extinct_union n, iUnion_inter]
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hu] at ht
  refine tendsto_nhds_unique ht ?_
  change Tendsto (fun r => μ (diedBy I J (r+n) ∩ Tree.cyl (parent I J) n u)) _ _
  simp_rw [h.joint_at H.death_pos H.word_pos]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (H.joint_limit n i u)

theorem Conjugate.measure_extinct (H : L.Conjugate δ p a)
    (h : BranchingMeasure δ p i μ) : μ (extinct I J) = ENNReal.ofReal (a i) := by
  have hall : Tree.cyl (parent I J) 0 () = univ :=
    eq_univ_of_forall fun _ => @Subsingleton.elim Unit _ _ _
  have he := H.cylinder_extinction h 0 ()
  rw [hall,inter_univ] at he
  simpa only [mass,weight,Pi.one_apply,one_mul] using he

/-- Equality on every measurable event of the entire tree. -/
theorem Conjugate.condition_infinite (H : L.Conjugate δ p a)
    (h : BranchingMeasure δ p i μ) (g : BranchingMeasure (fun _ => L.b) L.p i ν) :
    ProbabilityTheory.cond μ (extinct I J) = ν := by
  haveI := g.1
  symm
  refine Tree.ext_cyl (() : History I J 0) (fun _ => @Subsingleton.elim Unit _ _ _) ?_
  intro n u
  rw [g.2, ProbabilityTheory.cond_apply extinct_measurable, H.measure_extinct h,
    H.cylinder_extinction h, mul_comm _ (a i), ENNReal.ofReal_mul (H.interior i).1.le,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr (H.interior i).1).ne'
      ENNReal.ofReal_ne_top]

end «GL».Law
