module
public import Letac.Degree

/-!
For a light weight satisfying a(3−a) = 1, the recurrence stays in ℤ[a].
On this ring the trace of x²−x is nonnegative and vanishes only at zero
and one. This converts a finite energy identity into a pointwise result.
-/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset

def Quadratic (a x : ℝ) : Prop := ∃ c d : ℤ, x = (c : ℝ) + d * a

namespace Quadratic
variable {a x y : ℝ}

theorem zero : Quadratic a 0 := ⟨0,0, by simp⟩

theorem one : Quadratic a 1 := ⟨1,0, by simp⟩

theorem add (hx : Quadratic a x) (hy : Quadratic a y) : Quadratic a (x+y) := by
  obtain ⟨c,d,rfl⟩ := hx
  obtain ⟨e,g,rfl⟩ := hy
  exact ⟨c+e,d+g, by push_cast; ring⟩

theorem sub (hx : Quadratic a x) (hy : Quadratic a y) : Quadratic a (x-y) := by
  obtain ⟨c,d,rfl⟩ := hx
  obtain ⟨e,g,rfl⟩ := hy
  exact ⟨c-e,d-g, by push_cast; ring⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, Quadratic a (f i)) : Quadratic a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (a := a))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun k hk => hf k (mem_insert_of_mem hk))

theorem mul_a (hx : Quadratic a x) (he : a * (3-a) = 1) : Quadratic a (a*x) := by
  obtain ⟨c,d,rfl⟩ := hx
  refine ⟨-d,c+3*d,?_⟩
  push_cast
  linarith only [congrArg (fun z : ℝ => z * d) he]

end Quadratic

/-- Solve for the coefficient at unit zero by subtracting all other terms. -/
theorem b_quad (D : One) (he : D.a * (3-D.a) = 1) (j : ℤ) : Quadratic D.a (D.b j) := by
  suffices ∀ n : ℕ, ∀ k : ℤ, k < n → Quadratic D.a (D.b k) from
    this (j.toNat+1) j (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [D.neg k (by omega)]
    exact Quadratic.zero
  | succ n ih =>
    intro k hk
    have hr := D.hr
    have ht := D.ht
    have hm : Quadratic D.a (D.mass k) := by
      have h : D.mass k = 0 ∨ D.mass k = 1 := D.flat k
      rcases h with h | h
      · rw [h]; exact Quadratic.zero
      · rw [h]; exact Quadratic.one
    have hs : Quadratic D.a (∑ i ∈ (range (D.p+1)).erase 0, D.b (k-D.u i)) := by
      apply Quadratic.sum
      intro i hi
      obtain ⟨hi0,hip⟩ := mem_erase.mp hi
      have hu := D.ub (Nat.le_of_lt_succ (mem_range.mp hip)) (Nat.pos_of_ne_zero hi0)
      exact ih _ (by omega)
    have h := (hm.sub ((ih (k-D.t) (by omega)).mul_a he)).sub hs
    rw [mass, add_sub_cancel_right, ← add_sum_erase _ _ (show 0 ∈ range (D.p+1) by simp),
      add_sub_cancel_right, D.u0, sub_zero] at h
    exact h

/-- Multiplying a relation c + da = 0 by 3−a replaces d by −c.
Its absolute value strictly decreases unless both coefficients vanish. -/
private theorem quad_independent {a : ℝ} (ha : 0 < a) (hs : a < 1)
    (he : a * (3-a) = 1) (c d : ℤ) (h : (c : ℝ) + d * a = 0) : c = 0 ∧ d = 0 := by
  suffices ∀ n : ℕ, ∀ u v : ℤ, |v| ≤ n → (u : ℝ) + v * a = 0 → u = 0 ∧ v = 0 from
    this d.natAbs c d (by rw [Int.natCast_natAbs]) h
  intro n
  induction n with
  | zero =>
    intro u v hv huv
    have hv0 : v = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa using hv) (abs_nonneg _))
    simp [hv0] at huv
    exact ⟨huv,hv0⟩
  | succ n ih =>
    intro u v hv huv
    by_cases hv0 : v = 0
    · simp [hv0] at huv
      exact ⟨huv,hv0⟩
    have hlt : |(u : ℝ)| < |(v : ℝ)| := by
      rw [show (u : ℝ) = -(v * a) by linarith, abs_neg, abs_mul, abs_of_pos ha]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (by exact_mod_cast hv0)) hs
    have hlt' : |u| < |v| := by exact_mod_cast hlt
    have hnext : ((v+3*u : ℤ) : ℝ) + ((-u : ℤ) : ℝ) * a = 0 := by
      have hm := congrArg (fun x : ℝ => x * (3-a)) huv
      rw [add_mul, mul_assoc, he] at hm
      push_cast
      linarith
    obtain ⟨hu',hv'⟩ := ih (v+3*u) (-u) (by rw [abs_neg]; omega) hnext
    omega

private def constantPart (c d : ℤ) := c^2 - d^2 - c
private def linearPart (c d : ℤ) := 2*c*d + 3*d^2 - d
private def quadTrace (c d : ℤ) := 2 * constantPart c d + 3 * linearPart c d

private theorem trace_bound (c d : ℤ) :
    0 ≤ quadTrace c d ∧ (quadTrace c d = 0 → d = 0 ∧ (c = 0 ∨ c = 1)) := by
  by_cases hd : d = 0
  · subst d
    have hx : 0 ≤ c * (c-1) := by
      rcases le_or_gt c 0 with hc | hc
      · exact mul_nonneg_of_nonpos_of_nonpos hc (by omega)
      · exact mul_nonneg hc.le (by omega)
    have h : quadTrace c 0 = 2 * (c * (c-1)) := by
      unfold quadTrace constantPart linearPart
      ring
    rw [h]
    refine ⟨by omega, fun hz => ⟨rfl,?_⟩⟩
    have hz' : c * (c-1) = 0 := by omega
    exact (mul_eq_zero.mp hz').imp_right sub_eq_zero.mp
  · have hp : 0 < d^2 := sq_pos_of_ne_zero hd
    have hx := sq_nonneg (2*c+3*d-1)
    have h : 2 * quadTrace c d = (2*c+3*d-1)^2 + 5*d^2 - 1 := by
      unfold quadTrace constantPart linearPart
      ring
    omega

/-- A zero sum of x²−x on ℤ[a] forces each term to vanish. -/
theorem quad_energy {ι : Type} (s : Finset ι) (f : ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hs : a < 1) (he : a * (3-a) = 1) (hf : ∀ i ∈ s, Quadratic a (f i))
    (hen : ∑ i ∈ s, (f i ^ 2 - f i) = 0) : ∀ i ∈ s, f i = 0 ∨ f i = 1 := by
  unfold Quadratic at hf
  choose! c d hcd using hf
  have hsum : ((∑ i ∈ s, constantPart (c i) (d i) : ℤ) : ℝ) +
      ((∑ i ∈ s, linearPart (c i) (d i) : ℤ) : ℝ) * a = 0 := by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← sum_add_distrib, ← hen]
    apply sum_congr rfl
    intro i hi
    rw [hcd i hi]
    unfold constantPart linearPart
    push_cast
    linarith only [congrArg (fun x : ℝ => x * (d i : ℝ)^2) he]
  obtain ⟨hc,hd⟩ := quad_independent ha hs he _ _ hsum
  have htr : ∑ i ∈ s, quadTrace (c i) (d i) = 0 := by
    unfold quadTrace
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc, hd]
    simp
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => (trace_bound (c k) (d k)).1)).mp htr i hi
  obtain ⟨hd0,hc0⟩ := (trace_bound _ _).2 hz
  rcases hc0 with h | h <;> simp [hcd i hi, h, hd0]

end Letac.One
