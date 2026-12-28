module
public import Letac.NoQuad

/-!
If 1/a is one plus an early coefficient, it satisfies a monic quadratic
equation. Clearing powers of 1/a in the finite recurrence shows that a
belongs to the same quadratic ring. The only possible value is then ruled
out by the energy of the differences.
-/
public section
noncomputable section
namespace Letac.One
open Finset

variable (D : One)

private theorem scaled_mass {β x : ℝ} (hx : Quadratic β x) (j : ℤ) :
    Quadratic β (D.mass j * x) := by
  have h : D.mass j = 0 ∨ D.mass j = 1 := D.flat j
  rcases h with h | h
  · simpa [h] using (Quadratic.zero (a := β))
  · simpa [h] using hx

/-- Solve for the coefficient from unit zero after scaling by x. -/
private theorem scaled_coeff {β x : ℝ} {K : ℤ} (hx : Quadratic β x)
    (hl : ∀ j < K, Quadratic β (D.a * D.b (j-D.t) * x)) :
    ∀ j < K, Quadratic β (D.b j * x) := by
  have step (n : ℕ) : ∀ j : ℤ, j < n → j < K → Quadratic β (D.b j * x) := by
    induction n with
    | zero =>
      intro j hj _
      rw [D.neg j (by omega), zero_mul]
      exact Quadratic.zero
    | succ n ih =>
      intro j hj hjK
      have hs : Quadratic β (∑ i ∈ (range (D.p+1)).erase 0, D.b (j-D.u i) * x) := by
        apply Quadratic.sum
        intro i hi
        obtain ⟨hi0,hip⟩ := mem_erase.mp hi
        have := D.ub (Nat.le_of_lt_succ (mem_range.mp hip)) (Nat.pos_of_ne_zero hi0)
        have := D.hr
        exact ih _ (by omega) (by omega)
      have h := ((D.scaled_mass hx j).sub (hl j hjK)).sub hs
      rw [mass, add_mul, sum_mul, add_sub_cancel_right,
        ← add_sum_erase _ _ (show 0 ∈ range (D.p+1) by simp),
        add_sub_cancel_right, D.u0, sub_zero] at h
      exact h
  exact fun j hj => step (j.toNat+1) j (by omega) hj

private theorem early_affine {j : ℤ} (hj : j < 2*D.t) : Quadratic D.a (1 + D.b j) := by
  apply Quadratic.one.add
  rw [← mul_one (D.b j)]
  refine D.scaled_coeff Quadratic.one ?_ j hj
  intro k hk
  rcases D.binary (j := k-D.t) (by omega) with h | h
  · simpa [h] using (Quadratic.zero (a := D.a))
  · exact ⟨0,1,by simp [h]⟩

/-- First clear a power of β in each coefficient. Finiteness gives a common
power, which the mass equation lets us reduce one step at a time. -/
private theorem unscale {β : ℝ} (h : D.a * β = 1) {c d : ℤ}
    (he : β^2 = c*β + d) :
    ∀ j, Quadratic β (D.b j) ∧ Quadratic β (D.a * D.b j) := by
  have hp (k : ℕ) : Quadratic β (β^k) := by
    induction k with
    | zero => rw [pow_zero]; exact Quadratic.one
    | succ k ih =>
      obtain ⟨u,v,hv⟩ := ih
      refine ⟨v*d,u+v*c,?_⟩
      rw [pow_succ, hv]
      push_cast
      linarith only [congrArg (fun z : ℝ => v*z) he]
  have bounded (k : ℕ) : ∀ j : ℤ, j < k → Quadratic β (D.b j * β^k) := by
    induction k with
    | zero =>
      intro j hj
      rw [D.neg j (by omega), zero_mul]
      exact Quadratic.zero
    | succ k ih =>
      refine D.scaled_coeff (hp _) ?_
      intro j hj
      have := D.hr
      have := D.ht
      rw [pow_succ', mul_mul_mul_comm, h, one_mul]
      exact ih _ (by omega)
  have light {k : ℕ} (hk : ∀ j, Quadratic β (D.b j * β^k)) (j : ℤ) :
      Quadratic β (D.a * D.b j * β^k) := by
    have hs := (D.scaled_mass (hp k) (j+D.t)).sub (Quadratic.sum
      (s := range (D.p+1)) (f := fun i => D.b (j+D.t-D.u i) * β^k) (fun _ _ => hk _))
    rw [mass, add_mul, sum_mul, add_sub_cancel_left, add_sub_cancel_right] at hs
    exact hs
  have descend (k : ℕ) (hk : ∀ j, Quadratic β (D.b j * β^k)) :
      ∀ j, Quadratic β (D.b j) ∧ Quadratic β (D.a * D.b j) := by
    induction k with
    | zero => exact fun j => by simpa using And.intro (hk j) (light hk j)
    | succ k ih =>
      apply ih
      intro j
      have hs := light hk j
      rw [pow_succ', mul_mul_mul_comm, h, one_mul] at hs
      exact hs
  obtain ⟨N,hN⟩ := D.finite
  apply descend (N.toNat+1)
  intro j
  by_cases hj : j ≤ N
  · exact bounded _ _ (by omega)
  · rw [hN j (by omega), zero_mul]
    exact Quadratic.zero

/-- Multiplying a relation u + vβ = 0 by β−c+1 replaces v by u+v.
Its absolute value decreases since 0 < β−1 < 1. -/
private theorem independent {β : ℝ} (h₁ : 1 < β) (h₂ : β < 2) {c d : ℤ}
    (he : β^2 = c*β + d) (u v : ℤ) (h : (u : ℝ) + v*β = 0) : v = 0 := by
  suffices ∀ n : ℕ, ∀ x y : ℤ, |y| ≤ n → (x : ℝ) + y*β = 0 → y = 0 from
    this v.natAbs u v (by rw [Int.natCast_natAbs]) h
  intro n
  induction n with
  | zero =>
    intro x y hy _
    exact abs_eq_zero.mp (le_antisymm (by simpa using hy) (abs_nonneg _))
  | succ n ih =>
    intro x y hy hxy
    by_contra hy0
    have hlt : |(x : ℝ) + y| < |(y : ℝ)| := by
      rw [show (x : ℝ) + y = -(y * (β-1)) by linarith, abs_neg, abs_mul,
        abs_of_pos (sub_pos.mpr h₁)]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (by exact_mod_cast hy0)) (by linarith)
    have hlt' : |x+y| < |y| := by exact_mod_cast hlt
    have hnext : ((x*(1-c)+y*d : ℤ) : ℝ) + ((x+y : ℤ) : ℝ)*β = 0 := by
      push_cast
      linarith only [congrArg (fun z : ℝ => z*(β-c+1)) hxy, congrArg (fun z : ℝ => y*z) he]
    have hz := ih _ _ (by omega) hnext
    have hz' : (x : ℝ) + y = 0 := by exact_mod_cast hz
    exact (mul_ne_zero (show (y : ℝ) ≠ 0 by exact_mod_cast hy0)
      (sub_pos.mpr h₁).ne') (by linarith)

private theorem golden {β : ℝ} (h : D.a * β = 1) (h₁ : 1 < β) (h₂ : β < 2)
    {c d : ℤ} (hc : β = c + d*D.a) (he : β^2 = c*β + d)
    (ha : Quadratic β D.a) : β = 1+D.a := by
  obtain ⟨e,f,hf⟩ := ha
  have hu : ((c+d*e : ℤ) : ℝ) + ((d*f-1 : ℤ) : ℝ)*β = 0 := by
    push_cast
    linarith only [hc, congrArg (fun z : ℝ => d*z) hf]
  have hd := sub_eq_zero.mp (independent h₁ h₂ he _ _ hu)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with hd | hd
  · rw [hd, Int.cast_one, one_mul] at hc
    have h0 : (0 : ℝ) < c := by linarith [D.small]
    have h2 : (c : ℝ) < 2 := by linarith [D.ha]
    have h0' : 0 < c := by exact_mod_cast h0
    have h2' : c < 2 := by exact_mod_cast h2
    rw [hc, show c = 1 by omega, Int.cast_one]
  · rw [hd, Int.cast_neg, Int.cast_one, neg_one_mul] at hc
    have h1 : (1 : ℝ) < c := by linarith [D.ha]
    have h3 : (c : ℝ) < 3 := by linarith [D.small]
    have h1' : 1 < c := by exact_mod_cast h1
    have h3' : c < 3 := by exact_mod_cast h3
    rw [show c = 2 by omega, Int.cast_ofNat] at hc
    rw [hc] at h
    nlinarith [sq_pos_of_pos (sub_pos.mpr D.small)]

/-- The reciprocal of the light weight cannot be one plus an early coefficient. -/
theorem no_fraction {j : ℤ} (hj : j < 2*D.t) : D.a*(1+D.b j) ≠ 1 := by
  intro h
  let β := 1+D.b j
  change D.a * β = 1 at h
  have h₁ : 1 < β := by
    by_contra! hle
    exact (mul_le_of_le_one_right D.ha.le hle).not_gt (by rw [h]; exact D.small)
  have h₂ : β < 2 := by
    apply lt_of_le_of_ne (by unfold β; linarith [D.bound j])
    intro hb
    exact D.no_reciprocal 2 (by decide) (by simpa [hb] using h)
  obtain ⟨c,d,hc⟩ := D.early_affine hj
  change β = c + d*D.a at hc
  have he : β^2 = c*β + d := by
    linarith only [congrArg (fun z : ℝ => z*β) hc, congrArg (fun z : ℝ => d*z) h]
  have hq := D.unscale h he
  have hg := D.golden h h₁ h₂ hc he (by simpa [D.b0] using (hq 0).2)
  have ha : (1-D.a) * (3-(1-D.a)) = 1 := by rw [hg] at h; linarith
  have hd (n : ℤ) : Quadratic (1-D.a) (D.diff n) := by
    have hx : Quadratic β (D.diff n) :=
      (Quadratic.sum (s := range (D.p+1)) (f := fun i => D.b (D.u i-n))
        (fun _ _ => (hq _).1)).add (hq (D.t-n)).2
    obtain ⟨u,v,huv⟩ := hx
    exact ⟨u+2*v,-v,by rw [huv,hg]; push_cast; ring⟩
  obtain ⟨S,h0,hen⟩ := D.energy
  have hb := quad_energy S D.diff (sub_pos.mpr D.small) (by linarith [D.ha]) ha
    (fun i _ => hd i) hen 0 h0
  have hunit : 1 ≤ ∑ i ∈ range (D.p+1), D.b (D.u i) := by
    simpa [D.u0, D.b0] using single_le_sum (f := fun i => D.b (D.u i))
      (fun _ _ => D.bn _) (show 0 ∈ range (D.p+1) by simp)
  have ht : D.b D.t = 1-D.a := by simpa using D.low_unit D.hr D.b0
  have hgt : 1 < D.diff 0 := by
    simp only [diff, sub_zero, ht]
    exact lt_add_of_le_of_pos hunit (mul_pos D.ha (sub_pos.mpr D.small))
  rcases hb with h | h <;> linarith

end Letac.One
