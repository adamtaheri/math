import DiskSlice
import PlanarBridge

open Set Metric MeasureTheory
noncomputable section
namespace Steiner

structure Fit (S r : ℝ) (A : Set ℂ) : Prop where
  rad : 0 ≤ r
  size : r ≤ S
  meas : MeasurableSet A
  bound : A ⊆ ball 0 S
  eq : volume A = volume (ball (0:ℂ) r)

variable {A B C : Set ℂ} {a b c S : ℝ}

lemma Fit.target (h : Fit S a A) : ball (0:ℂ) a ⊆ ball 0 S :=
  ball_subset_ball h.size

lemma Fit.step (h : Fit S a A) {u : ℂ} (hu : ‖u‖ = 1) : Fit S a (symm u A) :=
  ⟨h.rad,h.size,measurable_symm _ h.meas,stable_region hu (h.rad.trans h.size) h.bound,
    (total_fixed hu h.meas h.bound).trans h.eq⟩

lemma Fit.decrease (h : Fit S a A) (hs : 0 < S) {u : ℂ} (hu : ‖u‖ = 1) :
    defect (symm u A) a ≤ defect A a :=
  le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) (defect_gain hs h.meas h.bound h.rad hu 0)

def factor (S : ℝ) := 2 * volume.real (closedBall (0:ℂ) (2*S)) + 1

lemma factor_pos (S : ℝ) : 0 < factor S := by
  unfold factor
  positivity

lemma Fit.improve (h : Fit S a A) (hs : 0 < S) {q : ℝ} (hq : 0 < q) (large : q ≤ defect A a) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ defect (symm u A) a + q^2 / factor S ≤ defect A a := by
  obtain ⟨t,good⟩ := exists_move hs h.meas measurableSet_ball
    (h.bound.trans ball_subset_closedBall) (h.target.trans ball_subset_closedBall)
    h.eq (hq.trans_le large)
  obtain ⟨u,hu,s,rfl⟩ := accessible t
  refine ⟨u,hu,?_⟩
  apply le_trans _ (defect_gain hs h.meas h.bound h.rad hu s)
  apply add_le_add le_rfl
  rw [div_le_iff₀ (factor_pos S),mul_comm]
  refine (pow_le_pow_left₀ hq.le large 2).trans (good.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg

theorem improve_three (ha : Fit S a A) (hb : Fit S b B) (hc : Fit S c C)
    (hs : 0 < S) {q : ℝ} (hq : 0 < q) (large : 3*q ≤ defect A a + defect B b + defect C c) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      defect (symm u A) a + defect (symm u B) b + defect (symm u C) c + q^2 / factor S ≤
        defect A a + defect B b + defect C c := by
  by_cases x : q ≤ defect A a
  · obtain ⟨u,hu,h⟩ := ha.improve hs hq x
    exact ⟨u,hu,by linarith only [h,hb.decrease hs hu,hc.decrease hs hu]⟩
  by_cases y : q ≤ defect B b
  · obtain ⟨u,hu,h⟩ := hb.improve hs hq y
    exact ⟨u,hu,by linarith only [h,ha.decrease hs hu,hc.decrease hs hu]⟩
  obtain ⟨u,hu,h⟩ := hc.improve hs hq (by linarith)
  exact ⟨u,hu,by linarith only [h,ha.decrease hs hu,hb.decrease hs hu]⟩

theorem finite_sums {A B C : Set ℂ} (ha : A ⊆ ball 0 S) (hb : B ⊆ ball 0 S) :
    volume (sums A B C) ≠ ⊤ := by
  have sub : sums A B C ⊆ ball (0:ℂ) S ×ˢ ball (0:ℂ) S :=
    fun _ h => ⟨ha h.1,hb h.2.1⟩
  apply measure_ne_top_of_subset sub
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne

#print axioms improve_three
end Steiner
