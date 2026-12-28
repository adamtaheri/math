module
public import Letac.PairSetup

/-! Coefficients forced by a sum of gap deviations at the boundary 2r. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

/-- The partial sum before the last step is still below 2r, so its translated
matrix determines the coefficients at 3r and t+3r. -/
private theorem last_step {z : ℤ} (hz : D.Excess z) (heq : z = 2*D.r) :
    D.b (3*D.r) = 0 ∧ D.b (D.t+3*D.r) = D.a := by
  have hr := D.hr
  cases hz with
  | zero => omega
  | @step j x k hj hx hk hg =>
    have hlt : j < 2*D.r := by omega
    have hunit := D.forced hj hlt
    have hz := D.unit_zero hunit (Nat.succ_le_of_lt hk) hk.le (Nat.succ_ne_self k)
    have ht := D.translated hunit hlt (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)
    rw [show j+D.u (k+1)-D.u k = 3*D.r by omega] at hz
    rw [ite_eq_left rfl, show D.t+j+D.u (k+1)-D.u k = D.t+3*D.r by omega] at ht
    exact ⟨hz,ht⟩

/-- All units strictly beyond 2r contribute zero to total t+3r. -/
private theorem beyond_boundary (ha : D.b (D.t+3*D.r) = D.a) {i : ℕ}
    (hi : i ≤ D.p) (hip : 1 < i) (hu : 2*D.r < D.u i) :
    D.b (D.t+3*D.r-D.u i) = 0 := by
  have hr := D.hr
  have hw : 3*D.r-D.u i < D.r := by omega
  have hz : D.b (3*D.r-D.u i) = 0 := by
    apply (D.binary (hw.trans D.ht)).resolve_right
    intro h1
    have ht := D.translated h1 (by omega) hi (show 0 < i by omega)
    rw [D.u0, sub_zero, show D.t+(3*D.r-D.u i)+D.u i = D.t+3*D.r by omega,
      ite_eq_right (by omega), ha] at ht
    exact D.ha.ne' ht
  have hb := D.low_binary hw hz
  rw [← add_sub_assoc] at hb
  apply hb.resolve_right
  intro h1
  have hle := (D.two_le (D.t+3*D.r) (Nat.zero_le _) hi (by omega)).trans (D.mass_le _)
  rw [D.u0, sub_zero, ha, h1] at hle
  linarith [D.ha]

theorem boundary (hex : D.Excess (2*D.r)) :
    D.b (D.t+2*D.r) = 1-D.a ∧ D.b (D.t+3*D.r) = D.a := by
  obtain ⟨hz,ha⟩ := D.last_step hex rfl
  refine ⟨?_,ha⟩
  have hr := D.hr
  have hp := D.hp
  have hle := D.term_le (D.t+3*D.r) (Nat.zero_le _)
  rw [D.u0, sub_zero, ha] at hle
  have hsum := D.eq_one (D.ha.trans_le hle)
  rw [mass, add_sub_cancel_left, hz, mul_zero, add_zero] at hsum
  have hsep (k : ℕ) (hk : k ≤ D.p) (hk1 : 1 < k) : 2*D.r ≤ D.u k := by
    have h := D.sep hk1 hk
    rw [D.u1] at h
    omega
  have hindex : D.t+3*D.r-D.u 1 = D.t+2*D.r := by rw [D.u1]; omega
  by_cases hu : ∃ i ≤ D.p, 1 < i ∧ D.u i = 2*D.r
  · -- A unit at 2r would leave just two contributions of weight a.
    obtain ⟨i,hi,hip,hui⟩ := hu
    have htwo := D.translated D.b0 (by omega) hi (show 0 < i by omega)
    rw [add_zero, D.u0, sub_zero, hui, ite_eq_right (by omega)] at htwo
    have hs : ({0,i} : Finset ℕ) ⊆ range (D.p+1) := by
      simp [insert_subset_iff]
      omega
    have hrest (k : ℕ) (hk : k ∈ range (D.p+1)) (hne : k ∉ ({0,i} : Finset ℕ)) :
        D.b (D.t+3*D.r-D.u k) = 0 := by
      have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
      simp at hne
      by_cases hk1 : k = 1
      · rw [hk1, hindex, htwo]
      have hkgt : 1 < k := by omega
      have hlow := hsep k hkp hkgt
      apply D.beyond_boundary ha hkp hkgt
      rcases lt_or_gt_of_ne hne.2 with h | h
      · have := D.sep h hi
        omega
      · have := D.sep h hkp
        omega
    have hone := D.translated D.b0 (by omega) hp (show 0 < 1 by decide)
    rw [add_zero, D.u0, sub_zero, D.u1, ite_eq_left rfl] at hone
    rw [← sum_subset hs hrest, sum_pair (by omega), D.u0, sub_zero, ha, hui,
      show D.t+3*D.r-2*D.r = D.t+D.r by omega, hone] at hsum
    have hn := D.no_reciprocal 2 (by decide)
    norm_num at hn
    exact (hn (by linarith)).elim
  · have hs : ({0,1} : Finset ℕ) ⊆ range (D.p+1) := by
      simp [insert_subset_iff]
      omega
    have hrest (k : ℕ) (hk : k ∈ range (D.p+1)) (hne : k ∉ ({0,1} : Finset ℕ)) :
        D.b (D.t+3*D.r-D.u k) = 0 := by
      have hkp := Nat.le_of_lt_succ (mem_range.mp hk)
      have hkgt : 1 < k := by simp at hne; omega
      exact D.beyond_boundary ha hkp hkgt
        ((hsep k hkp hkgt).lt_of_ne (fun h => hu ⟨k,hkp,hkgt,h.symm⟩))
    rw [← sum_subset hs hrest, sum_pair (by decide), D.u0, sub_zero, ha, hindex] at hsum
    linarith

end Letac.One
