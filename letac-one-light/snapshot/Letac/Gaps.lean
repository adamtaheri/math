module
public import Letac.Propagation
public import Letac.Translated
public import Letac.Degree

/-!
The semigroup assertion below also appears in DingTom23's
Letac-Gap/General/GapSemigroup.md. This derivation avoids a bound on
the degree or the assumption that the light coefficient is below 1/2.
-/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset

variable (D : One)

/-- At each step the light term sees zero by saturation at the input
unit. The one prohibited value 1/2 is ruled out by finite descent. -/
theorem close {j x : ℤ} (hj : D.b j = 1) (hx : 0 < x) (hlt : j+x < 2*D.r)
    {k : ℕ} (hk : k < D.p) (he : D.u (k+1) - D.u k = D.r+x) :
    D.b (j+x) = 1 := by
  have hz : D.b (D.r+(j+x)) = 0 := by
    rw [show D.r+(j+x) = j+D.u (k+1)-D.u k by omega]
    exact D.unit_zero hj hk (by omega) (by omega)
  apply D.propagate_local D.translated hj hx hlt hk he
  · simpa [hz] using D.small.ne
  · simpa [hz] using D.no_reciprocal 2 (by decide)

/-- Nonnegative sums of strictly positive gap deviations, including zero. -/
inductive Excess (D : One) : ℤ → Prop where
  | zero : Excess D 0
  | step {z x : ℤ} {k : ℕ} (hz : Excess D z) (hx : 0 < x)
      (hk : k < D.p) (he : D.u (k+1) - D.u k = D.r+x) : Excess D (z+x)

theorem extend {j z : ℤ} (hj : D.b j = 1) (hz : D.Excess z)
    (hlt : j+z < 2*D.r) : D.b (j+z) = 1 := by
  induction hz with
  | zero => simpa
  | step hz hx hk he ih =>
    rw [← add_assoc]
    exact D.close (ih (by omega)) hx (by omega) hk he

theorem forced {z : ℤ} (hz : D.Excess z) (hlt : z < 2*D.r) : D.b z = 1 := by
  simpa using D.extend D.b0 hz (by omega)

theorem no_difference {y z : ℤ} (hy : D.Excess y) (hz : D.Excess z)
    (hyl : y < 2*D.r) (hzl : z < 2*D.r) {i k : ℕ}
    (hi : i ≤ D.p) (hk : k ≤ D.p) (hne : i ≠ k) :
    y-z ≠ D.u i - D.u k := by
  intro he
  have h := D.unit_zero (D.forced hz hzl) hi hk hne
  rw [show z + D.u i - D.u k = y by omega, D.forced hy hyl] at h
  exact one_ne_zero h

theorem no_first : ¬ D.Excess D.r := by
  intro h
  have := D.hr
  exact D.no_difference h .zero (by omega) (by omega) D.hp (Nat.zero_le _) (by decide)
    (by rw [D.u1,D.u0])

end Letac.One
