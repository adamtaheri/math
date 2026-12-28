import OneRiesz
import TileBound
import DiskBalance

/-! From the planar rearrangement inequality to the three-tile comparison.
The Cartesian plane is identified with the complex plane by the
measure-preserving real and imaginary coordinate map. -/

open MeasureTheory Metric Set Real
noncomputable section
namespace Steiner

/-- The direct planar rearrangement statement, for bounded measurable sets. -/
def Planar : Prop :=
  ∀ (A B C : Set ℂ) (R a b c : ℝ), 0 < R → 0 ≤ a → 0 ≤ b → 0 ≤ c →
    MeasurableSet A → MeasurableSet B → MeasurableSet C →
    A ⊆ closedBall 0 R → B ⊆ closedBall 0 R → C ⊆ closedBall 0 R →
    volume A = volume (ball (0:ℂ) a) → volume B = volume (ball (0:ℂ) b) →
    volume C = volume (ball (0:ℂ) c) →
    volume (sums A B C) ≤ volume (sums (ball (0:ℂ) a) (ball (0:ℂ) b) (ball (0:ℂ) c))

namespace Bridge

open Grid2 Equi.DiskBalance

private def liftTiles (S : Finset Point) := Complex.measurableEquivRealProd ⁻¹' Tiles S

private lemma measurable_lift (S : Finset Point) : MeasurableSet (liftTiles S) :=
  (measurable_tiles S).preimage Complex.measurableEquivRealProd.measurable

private lemma bounded_lift (S : Finset Point) : Bornology.IsBounded (liftTiles S) := by
  let F := Complex.measurableEquivRealProd.symm
  have cont : Continuous F := Complex.equivRealProdCLM.symm.continuous
  let K := fun p : Point => F '' (Icc p.1 (p.1+1) ×ˢ Icc p.2 (p.2+1))
  have k (p : Point) : IsCompact (K p) :=
    (isCompact_Icc.prod isCompact_Icc).image cont
  have b : Bornology.IsBounded (⋃ p ∈ S, K p) :=
    (Bornology.isBounded_biUnion_finset S).mpr fun p _ => (k p).isBounded
  apply b.subset
  intro z hz
  obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp (show Complex.measurableEquivRealProd z ∈ Tiles S from hz)
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Complex.measurableEquivRealProd z,
    ⟨Ico_subset_Icc_self h.1,Ico_subset_Icc_self h.2⟩,
    Complex.measurableEquivRealProd.symm_apply_apply z⟩

private lemma sum_identity (A B C : Finset Point) :
    volume (sums (liftTiles A) (liftTiles B) (liftTiles C)) =
      volume (SetSum (Tiles A) (Tiles B) (Tiles C)) := by
  let e := Complex.measurableEquivRealProd
  have h : MeasurePreserving (Prod.map e e) volume volume :=
    Complex.volume_preserving_equiv_real_prod.prod Complex.volume_preserving_equiv_real_prod
  have eq : sums (liftTiles A) (liftTiles B) (liftTiles C) =
      Prod.map e e ⁻¹' SetSum (Tiles A) (Tiles B) (Tiles C) := rfl
  rw [eq]
  exact h.measure_preimage (measurable_setSum (measurable_tiles A) (measurable_tiles B)
    (measurable_tiles C)).nullMeasurableSet

private def rad (S : Finset Point) := √(volume.real (Tiles S)/π)

private lemma rad_area (S : Finset Point) : π*(rad S)^2 = volume.real (Tiles S) := by
  unfold rad
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ Real.pi_ne_zero]

private lemma volume_lift {S : Finset Point} (hs : Integral S) :
    volume (liftTiles S) = volume (ball (0:ℂ) (rad S)) := by
  rw [liftTiles,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurable_tiles S).nullMeasurableSet]
  have fin : volume (Tiles S) ≠ ⊤ := by rw [volume_tiles hs]; finiteness
  apply (ENNReal.toReal_eq_toReal fin measure_ball_lt_top.ne).mp
  rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ rad S from Real.sqrt_nonneg _)]
  simpa [NNReal.pi,Measure.real,mul_comm] using (rad_area S).symm

private lemma majorant (a b c : ℝ) :
    volume (sums (ball (0:ℂ) a) (ball (0:ℂ) b) (ball (0:ℂ) c)) ≤
      volume (domain (a^2) (b^2) (c^2)) := by
  apply measure_mono
  intro p hp
  simp only [sums,mem_setOf_eq,mem_ball,dist_zero_right] at hp
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) hp.1.le 2,
    pow_le_pow_left₀ (norm_nonneg _) hp.2.1.le 2,
    pow_le_pow_left₀ (norm_nonneg _) hp.2.2.le 2⟩

private lemma finite (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (domain (a^2) (b^2) (c^2)) ≠ ⊤ := by
  have sub : domain (a^2) (b^2) (c^2) ⊆ closedBall (0:ℂ) a ×ˢ closedBall (0:ℂ) b := by
    intro p h
    simp only [Set.mem_prod,mem_closedBall,dist_zero_right]
    exact ⟨le_of_sq_le_sq h.1 ha,le_of_sq_le_sq h.2.1 hb⟩
  apply measure_ne_top_of_subset sub
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne

end Bridge

open Grid2 Bridge

theorem tile_of_planar (h : Planar) : Equi.TileComparison := by
  intro A B C ia ib ic
  have bd := ((bounded_lift A).union (bounded_lift B)).union (bounded_lift C)
  obtain ⟨R,hr,sub⟩ := bd.subset_closedBall_lt 0 0
  have ha : 0 ≤ rad A := Real.sqrt_nonneg _
  have hb : 0 ≤ rad B := Real.sqrt_nonneg _
  have hc : 0 ≤ rad C := Real.sqrt_nonneg _
  have p := h (liftTiles A) (liftTiles B) (liftTiles C) R (rad A) (rad B) (rad C)
    hr ha hb hc (measurable_lift A) (measurable_lift B) (measurable_lift C)
    (fun _ hx => sub (.inl (.inl hx))) (fun _ hx => sub (.inl (.inr hx)))
    (fun _ hx => sub (.inr hx)) (volume_lift ia) (volume_lift ib) (volume_lift ic)
  rw [sum_identity] at p
  have bound := ENNReal.toReal_mono (Bridge.finite _ _ _ ha hb)
    (p.trans (majorant _ _ _))
  refine bound.trans ((Equi.DiskBalance.volume_le (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _)).trans_eq ?_)
  rw [Equi.capValue,←rad_area A,←rad_area B,←rad_area C]
  ring

end Steiner
end

