import Fit
open MeasureTheory Metric Set
noncomputable section
namespace Steiner

/-- Costs attainable with the prescribed masses and at least the initial
number (four-volume) of triples. -/
def costs (S a b c L : ℝ) : Set ℝ :=
  {t | ∃ A B C : Set ℂ, Fit S a A ∧ Fit S b B ∧ Fit S c C ∧
    L ≤ volume.real (sums A B C) ∧ defect A a + defect B b + defect C c = t}

theorem near_balls {A B C : Set ℂ} {S a b c : ℝ}
    (hs : 0 < S) (ha : Fit S a A) (hb : Fit S b B) (hc : Fit S c C)
    {q : ℝ} (hq : 0 < q) :
    ∃ x ∈ costs S a b c (volume.real (sums A B C)), x < 3*q := by
  let T := costs S a b c (volume.real (sums A B C))
  have ne : T.Nonempty := ⟨_,A,B,C,ha,hb,hc,le_rfl,rfl⟩
  have low : BddBelow T := by
    refine ⟨0,?_⟩
    rintro x ⟨U,V,W,_,_,_,_,rfl⟩
    exact add_nonneg (add_nonneg (defect_nonneg _ _) (defect_nonneg _ _)) (defect_nonneg _ _)
  have hp : 0 < q^2 / factor S := div_pos (by positivity) (factor_pos S)
  obtain ⟨x,hx,small⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf T) hp)
  refine ⟨x,hx,?_⟩
  by_contra! big
  obtain ⟨U,V,W,hu,hv,hw,rich,eq⟩ := hx
  obtain ⟨u,nu,gain⟩ := improve_three hu hv hw hs hq (big.trans_eq eq.symm)
  have count := sums_symm nu hu.meas hv.meas hw.meas (hu.bound.trans ball_subset_closedBall)
      (hv.bound.trans ball_subset_closedBall) (hw.bound.trans ball_subset_closedBall)
  have better : defect (symm u U) a + defect (symm u V) b + defect (symm u W) c ∈ T :=
    ⟨_,_,_,hu.step nu,hv.step nu,hw.step nu,
     rich.trans (ENNReal.toReal_mono (finite_sums (hu.step nu).bound (hv.step nu).bound) count),rfl⟩
  linarith only [small,gain,eq,csInf_le low better]

#print axioms near_balls
end Steiner
