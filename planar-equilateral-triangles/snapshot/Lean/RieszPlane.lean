import Approach
import SumLoss

open Set MeasureTheory Metric
noncomputable section
namespace Steiner

/-- Riesz rearrangement for the bounded three-set problem in the plane. -/
theorem planar : Planar := by
  intro A B C R a b c p ra rb rc ma mb mc ba bb bc va vb vc
  let S := R+a+b+c+1
  have hs : 0 < S := by unfold S; linarith
  have sub : closedBall (0:ℂ) R ⊆ ball 0 S :=
    closedBall_subset_ball (by unfold S; linarith)
  have fa : Fit S a A := ⟨ra,by unfold S; linarith,ma,ba.trans sub,va⟩
  have fb : Fit S b B := ⟨rb,by unfold S; linarith,mb,bb.trans sub,vb⟩
  have fc : Fit S c C := ⟨rc,by unfold S; linarith,mc,bc.trans sub,vc⟩
  apply (ENNReal.toReal_le_toReal (finite_sums fa.bound fb.bound)
    (finite_sums fa.target fb.target)).mp
  let V := volume.real (ball (0:ℂ) S)
  let L := volume.real (sums A B C)
  let D := volume.real (sums (ball (0:ℂ) a) (ball 0 b) (ball 0 c))
  change L ≤ D
  by_contra! h
  have nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let q := (L-D)/(3*(V+1))
  have hq : 0 < q := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨x,⟨U,W,Y,hu,hw,hy,g,eq⟩,small⟩ := near_balls hs fa fb fc hq
  have err : volume.real (sums U W Y) ≤ D + x*V := by
    rw [← eq]
    exact sumLoss hu.meas hw.meas hy.meas measurableSet_ball measurableSet_ball
      measurableSet_ball hu.bound hw.bound hy.bound fa.target fb.target fc.target
  have qeq : q * (3*(V+1)) = L-D := div_mul_cancel₀ _ (by positivity)
  change L ≤ volume.real (sums U W Y) at g
  linarith only [g,err,hq,qeq,mul_le_mul_of_nonneg_right small.le nonneg]

#print axioms planar
end Steiner
