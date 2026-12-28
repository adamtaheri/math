module
public import Letac.Pattern
public import Letac.Reverse

/-! Orientation-independent form of the boundary obstruction. -/
public section
noncomputable section
namespace Letac.One
variable (D : One)

theorem excess_transport {E : One} (hu : E.u = D.u) (hp : E.p = D.p) (hr : E.r = D.r)
    {x : ℤ} (hx : D.Excess x) : E.Excess x := by
  induction hx with
  | zero => exact .zero
  | @step z x k _ hx hk he ih =>
    exact .step ih hx (by rw [hp]; exact hk) (by rw [hu,hr]; exact he)

/-- The equality case in the gap-sum condition. No bound on the weight,
number of units, degree or size of the other die is required. -/
theorem alternating (hex : D.Excess (2*D.r)) :
    (∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ i % 2 = 0) ∧ D.p % 2 = 1 := by
  rcases le_or_gt (D.u D.p) (2*D.t) with h | h
  · exact D.oriented_pattern hex (.inl h)
  obtain ⟨E,hu,hp,hr,ht,-⟩ := D.reverse_exists h
  have hx := D.excess_transport hu hp hr hex
  have he : E.Excess (2*E.r) := by rw [hr]; exact hx
  have ho : E.u E.p ≤ 2*E.t := by rw [hu,hp,ht]; omega
  have heq := E.oriented_pattern he (.inl ho)
  rwa [hu,hp,hr] at heq

end Letac.One
