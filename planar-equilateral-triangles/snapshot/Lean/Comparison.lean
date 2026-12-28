import DiskStep
import Longest
import Radial
import Progressions

open MeasureTheory Metric Real Filter Set
open scoped Pointwise Topology
namespace Equi
noncomputable section

private theorem sliceVolume (x : ℂ) :
    volume (Prod.mk x ⁻¹' longSlice) =
    (ball (0:ℂ) 1).indicator (fun y =>
      ENNReal.ofReal Grid.lensConstant * ENNReal.ofReal (‖y‖^2)) x := by
  by_cases h : ‖x‖ < 1
  · have iden : Prod.mk x ⁻¹' longSlice = ball (0:ℂ) ‖x‖ ∩ ball (-x) ‖x‖ := by
      ext y
      simp [longSlice,mem_ball,dist_eq_norm,sub_neg_eq_add,h,add_comm y x]
    rw [iden,Set.indicator_of_mem (by simpa [mem_ball] using h)]
    by_cases e : x=0
    · simp [e]
    have area := lensArea (norm_pos_iff.mpr e) (norm_neg x)
    have finite : volume (ball (0:ℂ) ‖x‖ ∩ ball (-x) ‖x‖) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
    rw [Measure.real] at area
    rw [← ENNReal.ofReal_toReal finite, area]
    exact ENNReal.ofReal_mul Grid.constant_pos.le
  · have em : Prod.mk x ⁻¹' longSlice = ∅ := by ext; simp [longSlice,h]
    rw [em,measure_empty,Set.indicator_of_notMem (by simpa [mem_ball] using h)]

theorem unitVolume : volume unitDomain =
    3 * (ENNReal.ofReal Grid.lensConstant * ENNReal.ofReal (π/2)) := by
  rw [byLongest,Measure.volume_eq_prod,Measure.prod_apply measLong]
  simp_rw [sliceVolume]
  rw [lintegral_indicator measurableSet_ball,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radial]

def openTriples (R : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ ‖p.1+p.2‖ < R}

def closedTriples (R : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ closedBall (0:ℂ) R ∧ p.2 ∈ closedBall (0:ℂ) R ∧
    -(p.1+p.2) ∈ closedBall (0:ℂ) R}

private theorem scaleOpen {R : ℝ} (p : 0 < R) : openTriples R = R • unitDomain := by
  have test (a : ℂ × ℂ) : R • a ∈ openTriples R ↔ a ∈ unitDomain := by
    have eq (t : ℝ) : R*t < R ↔ t < 1 := by
      simpa using (mul_lt_mul_iff_right₀ p : R*t < R*1 ↔ t < 1)
    simp only [openTriples, unitDomain, Set.mem_setOf_eq, Prod.smul_fst,
      Prod.smul_snd,←smul_add,norm_smul,Real.norm_of_nonneg p.le,eq]
  ext a
  rw [mem_smul_set]
  constructor
  · intro h
    refine ⟨R⁻¹ • a,(test _).mp ?_,smul_inv_smul₀ p.ne' _⟩
    rwa [smul_inv_smul₀ p.ne']
  · rintro ⟨a,ha,rfl⟩
    exact (test a).mpr ha

local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℂ)

private theorem openFinite {R : ℝ} (p : 0 < R) : volume (openTriples R) ≠ ⊤ := by
  rw [scaleOpen p,Measure.addHaar_smul_of_nonneg volume p.le,unitVolume]
  finiteness

theorem openVolume {R : ℝ} (p : 0 < R) :
    volume.real (openTriples R) = beta*(π*R^2)^2 := by
  rw [Measure.real,scaleOpen p,Measure.addHaar_smul_of_nonneg volume p.le,unitVolume,
    Module.finrank_prod,Complex.finrank_real_complex,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Grid.constant_pos.le, ENNReal.toReal_ofReal (by positivity)]
  norm_num [Grid.constant_eq, tripleCoefficient]
  ring

theorem closedVolume {R : ℝ} (p : 0 < R) :
    volume.real (closedTriples R) = beta*(π*R^2)^2 := by
  have inc {r : ℝ} (h : R < r) : closedTriples R ⊆ openTriples r := by
    intro x hx
    simp only [closedTriples,mem_setOf,mem_closedBall,dist_zero_right,norm_neg] at hx
    exact ⟨hx.1.trans_lt h,hx.2.1.trans_lt h,hx.2.2.trans_lt h⟩
  have sub : openTriples R ⊆ closedTriples R := by
    intro x hx
    simp only [closedTriples,mem_setOf,mem_closedBall,dist_zero_right,norm_neg]
    exact ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
  have finite := measure_ne_top_of_subset (inc (show R<R+1 by linarith))
    (openFinite (by linarith))
  apply le_antisymm
  · have cont : Continuous (fun r : ℝ => beta*(π*r^2)^2) := by fun_prop
    apply ge_of_tendsto ((cont.tendsto R).mono_left (nhdsWithin_le_nhds (s:=Ioi R)))
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have h := p.trans hr
    rw [← openVolume h]
    exact measureReal_mono (inc hr) (openFinite h)
  · rw [← openVolume p]
    exact measureReal_mono sub finite

/-- The geometric input uses actual four-dimensional volume, not its evaluation. -/
def ShaoClosed : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A B C : Finset ℂ,
    0 < A.card → A.card = C.card → B.card = C.card →
    ∀ R : ℝ, 0 < R → volume.real (closedBall (0:ℂ) R) = C.card →
    volume.real (closedTriples R) + e * (↑(A ∪ B ∪ C).card:ℝ)^2 ≤ (triples A B C).card →
    ∃ (a h : ℂ) (m : ℕ),
      d * (A ∪ B ∪ C).card ≤ (((A ∪ B ∪ C) ∩ progression a h m).card : ℝ)

theorem progression_of_closed (input : ShaoClosed) : ShaoProgressions := by
  intro e he
  obtain ⟨d,hd,g⟩ := input e he
  refine ⟨d,hd,?_⟩
  intro A B C ha ac bc rich
  let R := Real.sqrt (C.card / π)
  have hc : 0 < C.card := ac ▸ ha
  have hr : 0 < R := by unfold R; positivity
  have area : π*R^2 = C.card := by
    rw [show R^2 = C.card / π from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ pi_pos.ne']
  apply g A B C ha ac bc R hr
  · rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le]
    simpa [NNReal.pi,mul_comm] using area
  · rw [closedVolume hr,area]
    rw [capValue] at rich
    exact rich.le

/-- Only the stated specialization of Shao's inverse theorem is a mathematical input. -/
theorem equilateral_of_closed (input : ShaoClosed) :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) :=
  Grid.limit_of_upper (caps_of_progressions (progression_of_closed input))

end
end Equi
