module
public import Letac.Boundary
public import Letac.Pairing

/-! The boundary forces disjoint pairs and alternating small and large gaps. -/
public section
noncomputable section
namespace Letac.One
variable (D : One)

theorem no_twice (hex : D.Excess (2*D.r)) {i : ℕ} (hi : i+2 ≤ D.p) :
    D.u (i+2) ≠ D.u i + 2*D.r := by
  intro he
  have hr := D.hr
  have hv := D.translated D.b0 (by omega) hi (by omega : i < i+2)
  rw [ite_eq_right (by omega),
    show D.t+0+D.u (i+2)-D.u i = D.t+2*D.r by omega,
    (D.boundary hex).1] at hv
  linarith [D.small]

theorem exact_step {k i : ℕ} (hi : i ≤ D.p) (hk : k ≤ D.p)
    (h : D.u k = D.u i + D.r) : k = i+1 := by
  have hr := D.hr
  rcases lt_trichotomy k i with hki | hki | hki
  · have := D.sep hki hi
    omega
  · rw [hki] at h; omega
  · by_contra hne
    have := D.step i (by omega)
    have := D.sep (by omega : i+1 < k) hk
    omega

/-- If the excess semigroup hits 2r, the gaps of length r occur at
exactly the even starting indices. In particular, p+1 is even. -/
theorem pattern (hex : D.Excess (2*D.r)) (hp : D.Pairs) :
    (∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ i % 2 = 0) ∧ D.p % 2 = 1 := by
  have he : ∀ i ≤ D.p, i % 2 = 0 → i < D.p ∧ D.u (i+1) = D.u i + D.r := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hpar
      obtain ⟨k,hk,h | h⟩ := hp i hi
      · have hx := D.exact_step hi hk h
        exact ⟨by omega,by rw [← hx]; exact h⟩
      · have hx := D.exact_step hk hi h
        obtain ⟨_,hg⟩ := ih (i-2) (by omega) (by omega) (by omega)
        rw [show i-2+1 = k by omega] at hg
        have hn := D.no_twice hex (i := i-2) (by omega)
        rw [show i-2+2 = i by omega] at hn
        omega
  constructor
  · intro i hi
    refine ⟨?_,fun h => (he i hi.le h).2⟩
    intro hu
    by_contra hne
    obtain ⟨_,hg⟩ := he (i-1) (by omega) (by omega)
    rw [show i-1+1 = i by omega] at hg
    have hn := D.no_twice hex (i := i-1) (by omega)
    rw [show i-1+2 = i+1 by omega] at hn
    omega
  · by_contra hn
    have := (he D.p le_rfl (by omega)).1
    omega

theorem oriented_pattern (hex : D.Excess (2*D.r))
    (hor : D.u D.p ≤ 2*D.t ∨ D.a < 1/2) :
    (∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ i % 2 = 0) ∧ D.p % 2 = 1 :=
  D.pattern hex (D.pair_if (D.boundary hex).1 hor)

end Letac.One
