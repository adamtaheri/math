module
public import Letac.Energy
public import Letac.Early
public import Letac.Quadratic

/-! Excluding the quadratic light weight by the energy of differences. -/
public section
noncomputable section
namespace Letac.One
open Finset

/-- Difference zero receives weight one at the origin and a strictly positive
contribution from the light label. This contradicts the quadratic trace bound. -/
theorem no_quadratic (D : One) : D.a * (3-D.a) ≠ 1 := by
  intro he
  obtain ⟨S,h0,hen⟩ := D.energy
  have hq (n : ℤ) : Quadratic D.a (D.diff n) := by
    unfold diff
    exact Quadratic.add (Quadratic.sum fun _ _ => D.b_quad he _)
      ((D.b_quad he _).mul_a he)
  have hb := quad_energy S D.diff D.ha D.small he (fun i _ => hq i) hen 0 h0
  have hunit : 1 ≤ ∑ i ∈ range (D.p+1), D.b (D.u i) := by
    simpa [D.u0, D.b0] using single_le_sum (f := fun i => D.b (D.u i))
      (fun _ _ => D.bn _) (show 0 ∈ range (D.p+1) by simp)
  have ht : D.b D.t = 1-D.a := by simpa using D.low_unit D.hr D.b0
  have hgt : 1 < D.diff 0 := by
    simp only [diff, sub_zero, ht]
    exact lt_add_of_le_of_pos hunit (mul_pos D.ha (sub_pos.mpr D.small))
  rcases hb with h | h <;> linarith

end Letac.One
