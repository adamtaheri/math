import Frontier.Tree
import Mathlib.Probability.ConditionalProbability

/-! # Measures determined by the cylinder probabilities -/

namespace «GL».Tree
open MeasureTheory Set
open scoped Classical ENNReal

variable {X : ℕ → Type} {π : ∀ n, X (n+1) → X n}

theorem agree {x y : Path π} {n m : ℕ} (h : n ≤ m)
    (he : x.atLevel m = y.atLevel m) : x.atLevel n = y.atLevel n := by
  induction h with
  | refl => exact he
  | @step m _ ih => exact ih (by rw [← x.consistent m, ← y.consistent m, he])

theorem same_branch {n m : ℕ} (h : n ≤ m) (x : Path π) :
    cyl π n (x.atLevel n) ∩ cyl π m (x.atLevel m) = cyl π m (x.atLevel m) :=
  Set.inter_eq_right.mpr (fun _ he => agree h he)

theorem ext_cyl {μ ν : Measure (Path π)} [IsFiniteMeasure μ]
    (u : X 0) (hu : ∀ v : X 0, v = u)
    (he : ∀ n t, μ (cyl π n t) = ν (cyl π n t)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion {s | ∃ n t, s = cyl π n t}
    (fun _ => cyl π 0 u) rfl ?_ ?_ (fun _ => ⟨0,u,rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rintro _ ⟨n,t,rfl⟩ _ ⟨m,v,rfl⟩ ⟨x,ht,hv⟩
    change x.atLevel n = t at ht
    change x.atLevel m = v at hv
    subst t v
    rcases le_total n m with h|h
    · exact ⟨m,_,same_branch h x⟩
    · exact ⟨n,_,(inter_comm _ _).trans (same_branch h x)⟩
  · rw [iUnion_const]
    exact eq_univ_of_forall fun _ => hu _
  · rintro _ ⟨n,t,rfl⟩
    exact he n t

variable [∀ n, Fintype (X n)]
theorem event_union (n : ℕ) (P : X n → Prop) :
    {ω : Path π | P (ω.atLevel n)} =
      ⋃ t ∈ Finset.univ.filter P, cyl π n t := by
  ext ω
  simp [cyl]

theorem event_measurable (n : ℕ) (P : X n → Prop) :
    MeasurableSet {ω : Path π | P (ω.atLevel n)} := by
  rw [event_union]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurable_cyl _ _ _)

theorem event_measure (μ : Measure (Path π)) (n : ℕ) (P : X n → Prop) :
    μ {ω | P (ω.atLevel n)} = ∑ t with P t, μ (cyl π n t) := by
  rw [event_union]
  apply measure_biUnion_finset _ (fun _ _ => measurable_cyl _ _ _)
  intro a _ b _ hab
  exact disjoint_left.mpr fun _ ha hb => hab (Eq.trans (Eq.symm ha) hb)

end «GL».Tree
