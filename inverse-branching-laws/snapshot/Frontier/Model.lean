import Frontier.Core
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Finite offspring laws

An outcome is empty, with probability `b`, or an assignment of child types to
the slots in `J`. The mean matrix counts slots of each type. The extended
generating function is continuous on the positive orthant including infinity.
-/
noncomputable section
namespace «GL»
open Finset
open scoped Classical ENNReal

/-- A common probability of no children and positive masses on every ordered word. -/
structure Law (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] where
  b : ℝ
  p : I → (J → I) → ℝ
  bpos : 0 < b
  pos : ∀ i w, 0 < p i w
  prob : ∀ i, b + ∑ w, p i w = 1

namespace Law
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Offspring generating function, with one coordinate per parent type. -/
def pgf (L : Law I J) (x : I → ℝ) (i : I) : ℝ :=
  L.b + ∑ w, L.p i w * monomial x w

/-- Number of children of type `k` in a nonempty outcome. -/
def count (w : J → I) (k : I) : ℕ := ∑ j, if w j = k then 1 else 0

theorem sum_count (w : J → I) : ∑ k, count w k = Fintype.card J := by
  unfold count
  rw [sum_comm]
  simp

/-- Expected number of type `k` children from a type `i` parent. -/
def mean (L : Law I J) : Matrix I I ℝ :=
  Matrix.of fun i k => ∑ w, L.p i w * (count w k : ℝ)

theorem mean_pos [Nonempty J] (L : Law I J) (i k : I) : 0 < L.mean i k := by
  refine sum_pos' (fun w _ => mul_nonneg (L.pos i w).le (Nat.cast_nonneg _)) ?_
  refine ⟨fun _ => k, mem_univ _, mul_pos (L.pos i _) ?_⟩
  simp [count, Fintype.card_pos]

theorem sum_mean (L : Law I J) (i : I) :
    ∑ k, L.mean i k = (Fintype.card J : ℝ) * (1 - L.b) := by
  simp only [mean, Matrix.of_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, ← Nat.cast_sum, sum_count]
  rw [← sum_mul]
  have hp : ∑ w, L.p i w = 1 - L.b := by linarith [L.prob i]
  rw [hp, mul_comm]

/-- Strictly positive mean matrix, which implies positive regularity with exponent one. -/
def PositiveRegular (L : Law I J) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (L.mean ^ n) i k

/-- An outcome of positive probability with at least two children. -/
def Nonsingular (L : Law I J) : Prop :=
  ∃ i w, 0 < L.p i w ∧ 2 ≤ ∑ k, count w k

/-- All eigenvalues of the mean matrix are inside the open complex unit disk. -/
def Subcritical (L : Law I J) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (L.mean.map Complex.ofReal)) μ → ‖μ‖ < 1

theorem positiveRegular [Nonempty J] (L : Law I J) : L.PositiveRegular := by
  refine ⟨1, Nat.one_pos, fun i k => ?_⟩
  rw [pow_one]
  exact L.mean_pos i k

theorem nonsingular [Nonempty I] (L : Law I J) (hJ : 2 ≤ Fintype.card J) :
    L.Nonsingular := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨i, fun _ => i, L.pos i _, by rw [sum_count]; exact hJ⟩

theorem eigenvalue_bound [Nonempty J] (L : Law I J) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (L.mean.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ (Fintype.card J : ℝ) * (1 - L.b) := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [mem_closedBall_iff_norm] at hi
  have hn (k : I) : ‖(L.mean.map Complex.ofReal) i k‖ = L.mean i k := by
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (L.mean_pos i k)]
  calc
    ‖μ‖ ≤ ‖μ - (L.mean.map Complex.ofReal) i i‖ + ‖(L.mean.map Complex.ofReal) i i‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (∑ k ∈ univ.erase i, ‖(L.mean.map Complex.ofReal) i k‖) +
        ‖(L.mean.map Complex.ofReal) i i‖ := add_le_add_right hi _
    _ = ∑ k, L.mean i k := by
      simp_rw [hn]
      rw [add_comm, add_sum_erase univ (L.mean i) (mem_univ i)]
    _ = _ := L.sum_mean i

theorem subcritical [Nonempty J] (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    L.Subcritical := fun _ hμ => lt_of_le_of_lt (L.eigenvalue_bound hμ) h

/-- The positive orthant in extended nonnegative reals, including infinite coordinates. -/
def orthant (I : Type) : Set (I → ℝ≥0∞) := {x | ∀ i, 0 < x i}

/-- Generating function evaluated directly in extended nonnegative reals. -/
def extended (L : Law I J) (x : I → ℝ≥0∞) (i : I) : ℝ≥0∞ :=
  ENNReal.ofReal L.b + ∑ w, ENNReal.ofReal (L.p i w) * ∏ j, x (w j)

theorem extended_pos (L : Law I J) (x : I → ℝ≥0∞) (i : I) :
    0 < L.extended x i :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr L.bpos) le_self_add

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem continuousOn_word (w : J → I) (s : Finset J) :
    ContinuousOn (fun x : I → ℝ≥0∞ => ∏ j ∈ s, x (w j)) (orthant I) := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert j s hj ih =>
    simp_rw [prod_insert hj]
    refine (continuous_apply (w j)).continuousOn.ennreal_mul ih ?_ ?_
    · exact fun x hx => Or.inl (ne_of_gt (hx _))
    · exact fun x hx => Or.inl (prod_ne_zero_iff.mpr fun _ _ => ne_of_gt (hx _))

theorem continuousOn_extended (L : Law I J) (i : I) :
    ContinuousOn (fun x => L.extended x i) (orthant I) := by
  apply continuousOn_const.add
  refine continuousOn_finset_sum univ fun w _ => ?_
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_continuousOn
    (continuousOn_word w univ)

/-- Conditions I–III of Gwynne and Liu, Theorem 1.4. -/
structure Admissible (L : Law I J) : Prop where
  subcritical : L.Subcritical
  positiveRegular : L.PositiveRegular
  nonsingular : L.Nonsingular
  positive : ∀ x ∈ orthant I, ∀ i, 0 < L.extended x i
  continuous : ∀ i, ContinuousOn (fun x => L.extended x i) (orthant I)

theorem admissible [Nonempty I] [Nonempty J] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) (hJ : 2 ≤ Fintype.card J) :
    L.Admissible where
  subcritical := L.subcritical h
  positiveRegular := L.positiveRegular
  nonsingular := L.nonsingular hJ
  positive := fun x _ i => L.extended_pos x i
  continuous := L.continuousOn_extended

end Law
end «GL»
