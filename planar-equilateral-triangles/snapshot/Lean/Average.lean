import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Metric Set
noncomputable section
namespace Steiner

/-- Points in the excess of A over D sent into the deficit by translation. -/
def moved (A D : Set ℂ) (t : ℂ) : Set ℂ :=
  {z | z ∈ A ∧ z ∉ D ∧ z+t ∈ D ∧ z+t ∉ A}

/-- Average the mass moved from the excess to the deficit over translations.
The substitution (t,z) ↦ (z,z+t) preserves product measure. -/
theorem moved_integral {A D : Set ℂ} (ha : MeasurableSet A) (hd : MeasurableSet D) :
    (∫⁻ t : ℂ, volume (moved A D t)) = volume (A \ D) * volume (D \ A) := by
  let F := fun p : ℂ × ℂ => (p.2,p.2+p.1)
  have sw : MeasurePreserving F ((volume : Measure ℂ).prod volume)
      ((volume : Measure ℂ).prod volume) :=
    (measurePreserving_prod_add volume volume).comp Measure.measurePreserving_swap
  have hm := (ha.diff hd).prod (hd.diff ha)
  have fib (t : ℂ) : Prod.mk t ⁻¹' (F ⁻¹' ((A \ D) ×ˢ (D \ A))) = moved A D t := by
    ext z
    simp only [F,moved,mem_preimage,mem_prod,mem_diff,mem_setOf_eq,and_assoc]
  rw [←Measure.prod_prod,←sw.measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply (hm.preimage sw.measurable)]
  simp_rw [fib]

private lemma no_move {A D : Set ℂ} {R : ℝ}
    (ba : A ⊆ closedBall 0 R) (bd : D ⊆ closedBall 0 R)
    {t : ℂ} (ht : t ∉ closedBall 0 (2*R)) : moved A D t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  have b₁ := ba hz.1
  have b₂ := bd hz.2.2.1
  apply ht
  rw [mem_closedBall,dist_zero_right] at b₁ b₂ ⊢
  have sub : ‖t‖ ≤ ‖z+t‖ + ‖z‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (z+t) z
  linarith

/-- A translation from the disk of radius 2R moves at least half
the average mass from the excess into the deficit. -/
theorem exists_move {A D : Set ℂ} {R : ℝ} (hr : 0 < R)
    (ha : MeasurableSet A) (hd : MeasurableSet D)
    (ba : A ⊆ closedBall 0 R) (bd : D ⊆ closedBall 0 R)
    (same : volume A = volume D) (hp : 0 < volume.real (A \ D)) :
    ∃ t : ℂ, (volume.real (A \ D))^2 ≤
      2 * volume.real (closedBall (0:ℂ) (2*R)) * volume.real (moved A D t) := by
  have fa : volume A ≠ ⊤ := measure_ne_top_of_subset ba measure_closedBall_lt_top.ne
  have fd : volume D ≠ ⊤ := measure_ne_top_of_subset bd measure_closedBall_lt_top.ne
  have matchVol : volume (D \ A) = volume (A \ D) := by
    rw [measure_diff' D ha.nullMeasurableSet fa,measure_diff' A hd.nullMeasurableSet fd,
      union_comm D A,same]
  let B := closedBall (0:ℂ) (2*R)
  let m := volume.real (A \ D)
  have fb : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have bp : 0 < volume.real B := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:ℂ) (show 0 < 2*R by positivity)).ne' fb
  let q := m^2 / (2*volume.real B)
  have qpos : 0 ≤ q := div_nonneg (sq_nonneg _) (by positivity)
  by_contra! miss
  have upper : (∫⁻ t : ℂ, volume (moved A D t)) ≤
      ∫⁻ t : ℂ, B.indicator (fun _ => ENNReal.ofReal q) t := by
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]
      have fin : volume (moved A D t) ≠ ⊤ :=
        measure_ne_top_of_subset (fun _ h => h.1) fa
      apply (ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal qpos]
      change volume.real (moved A D t) ≤ m^2 / (2*volume.real B)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (miss t).le
    · simp only [no_move ba bd ht,measure_empty]
      exact zero_le _
  have mb : MeasurableSet B := measurableSet_closedBall
  rw [moved_integral ha hd,matchVol,lintegral_indicator mb,setLIntegral_const] at upper
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fb) upper
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal qpos] at real
  change m*m ≤ q * volume.real B at real
  have eq : q * volume.real B = m^2/2 := by
    unfold q
    field_simp
  have pos : 0 < m^2 := pow_pos hp 2
  linarith only [real,eq,pos]

end Steiner
end

