import SteinerBase
import Mathlib.MeasureTheory.Group.Prod

/-! Stability of the planar sum volume under changes to its three sets. -/

open MeasureTheory Metric Set
noncomputable section
namespace Steiner

/-- A point lost from the sum set must fail at least one of the three new
membership tests. For the last test, use the shear sending the second
coordinate to the sum of the two coordinates. The bounds on D and E ensure
that the new sum set has finite measure when passing to real volumes. -/
theorem sumLoss {A B C D E F : Set ℂ} {S : ℝ}
    (_ha : MeasurableSet A) (_hb : MeasurableSet B) (hc : MeasurableSet C)
    (_hd : MeasurableSet D) (_he : MeasurableSet E) (hf : MeasurableSet F)
    (a : A ⊆ ball 0 S) (b : B ⊆ ball 0 S) (c : C ⊆ ball 0 S)
    (d : D ⊆ ball 0 S) (e : E ⊆ ball 0 S) (_f : F ⊆ ball 0 S) :
    volume.real (sums A B C) ≤ volume.real (sums D E F) +
      (volume.real (A \ D) + volume.real (B \ E) + volume.real (C \ F)) *
        volume.real (ball (0 : ℂ) S) := by
  let U := ball (0 : ℂ) S
  let shift : ℂ × ℂ → ℂ × ℂ := fun p => (p.1,p.1+p.2)
  have mp : MeasurePreserving shift volume volume := measurePreserving_prod_add volume volume
  let X := (A \ D) ×ˢ U
  let Y := U ×ˢ (B \ E)
  let Z := shift ⁻¹' (U ×ˢ (C \ F))
  have ub : sums A B C ⊆ sums D E F ∪ X ∪ Y ∪ Z := by
    rintro ⟨x,y⟩ ⟨ax,by',cz⟩
    by_cases dx : x ∈ D
    · by_cases ey : y ∈ E
      · by_cases fz : x+y ∈ F
        · exact Or.inl (Or.inl (Or.inl ⟨dx,ey,fz⟩))
        · exact Or.inr ⟨a ax,cz,fz⟩
      · exact Or.inl (Or.inr ⟨a ax,by',ey⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨ax,dx⟩,b by'⟩))
  have v : volume (sums A B C) ≤ volume (sums D E F) +
      (volume (A \ D) + volume (B \ E) + volume (C \ F)) * volume U := calc
    _ ≤ volume (sums D E F ∪ X ∪ Y ∪ Z) := measure_mono ub
    _ ≤ volume (sums D E F) + volume X + volume Y + volume Z :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ = _ := by
      unfold Z X Y
      rw [mp.measure_preimage (measurableSet_ball.prod (hc.diff hf)).nullMeasurableSet]
      simp only [Measure.volume_eq_prod,Measure.prod_prod]
      ring
  have vu : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have vd : volume (sums D E F) ≠ ⊤ := by
    have hi : sums D E F ⊆ U ×ˢ U := fun _ h => ⟨d h.1,e h.2.1⟩
    apply measure_ne_top_of_subset hi
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top vu vu
  have va : volume (A \ D) ≠ ⊤ := measure_ne_top_of_subset (diff_subset.trans a) vu
  have vb : volume (B \ E) ≠ ⊤ := measure_ne_top_of_subset (diff_subset.trans b) vu
  have vc : volume (C \ F) ≠ ⊤ := measure_ne_top_of_subset (diff_subset.trans c) vu
  have vab := ENNReal.add_ne_top.mpr ⟨va,vb⟩
  have vm := ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨vab,vc⟩) vu
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vd,vm⟩) v
  rw [ENNReal.toReal_add vd vm, ENNReal.toReal_mul, ENNReal.toReal_add vab vc,
    ENNReal.toReal_add va vb] at h
  exact h

#print axioms sumLoss
end Steiner
