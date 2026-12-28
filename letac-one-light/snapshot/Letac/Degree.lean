module
public import Letac.One

/-!
The coefficient recurrence controls both the degree of early coefficients
and the denominators that would occur if the light weight were a reciprocal.
-/
@[expose] public section
noncomputable section
namespace Letac.One
open Finset

variable (D : One)

/-- No integral polynomial of degree at most three with constant term −1
vanishes at the light weight. -/
def Free (D : One) : Prop :=
  ∀ z₀ z₁ z₂ : ℤ, D.a * ((z₀ : ℝ) + z₁ * D.a + z₂ * D.a ^ 2) ≠ 1

private def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

private theorem whole_sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨z-w, by simp⟩

private theorem whole_mass (j : ℤ) : Whole (D.mass j) := by
  have h : D.mass j = 0 ∨ D.mass j = 1 := D.flat j
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

private theorem sub_sum_closed {P : ℝ → Prop}
    (sub : ∀ {x y}, P x → P y → P (x - y)) (s : Finset ℕ) (f : ℕ → ℝ)
    {x : ℝ} (hx : P x) (hf : ∀ i ∈ s, P (f i)) : P (x - ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm, ← sub_sub]
    exact sub (ih fun k hk => hf k (mem_insert_of_mem hk)) (hf i (mem_insert_self ..))

/-- Solve successively for the term from unit zero. Below any given cutoff,
a class closed under subtraction and containing the integers need only be
checked on the light contributions. -/
private theorem coeff_closed {P : ℝ → Prop} {K : ℤ}
    (ints : ∀ z : ℤ, P z) (sub : ∀ {x y}, P x → P y → P (x - y))
    (light : ∀ j < K, P (D.a * D.b (j-D.t))) : ∀ j < K, P (D.b j) := by
  have step (n : ℕ) : ∀ j : ℤ, j < n → j < K → P (D.b j) := by
    induction n with
    | zero =>
      intro j hj _
      rw [D.neg j (by omega)]
      simpa using ints 0
    | succ n ih =>
      intro j hj hk
      have hm : P (D.mass j) := by
        obtain ⟨z,hz⟩ := D.whole_mass j
        exact hz.symm ▸ ints z
      have h := sub_sum_closed sub ((range (D.p+1)).erase 0) (fun i => D.b (j-D.u i))
        (sub hm (light j hk)) (by
          intro i hi
          obtain ⟨hi0,hip⟩ := mem_erase.mp hi
          have := mem_range.mp hip
          have := D.ub (k := i) (by omega) (by omega)
          have := D.hr
          exact ih _ (by omega) (by omega))
      unfold mass at h
      rw [add_sub_cancel_right, ← add_sum_erase _ _ (show 0 ∈ range (D.p+1) by simp),
        add_sub_cancel_right, D.u0, sub_zero] at h
      exact h
  intro j hj
  exact step (j.toNat + 1) j (by omega) hj

private theorem early_whole : ∀ j < D.t, Whole (D.b j) := by
  refine D.coeff_closed (P := Whole) (fun z => ⟨z,rfl⟩) whole_sub ?_
  intro j hj
  exact ⟨0, by simp [D.neg (j-D.t) (by omega)]⟩

private theorem early_linear :
    ∀ j < 2*D.t, ∃ z w : ℤ, D.b j = (z : ℝ) + w * D.a := by
  refine D.coeff_closed (P := fun x => ∃ z w : ℤ, x = (z : ℝ) + w * D.a) ?_ ?_ ?_
  · exact fun z => ⟨z,0, by simp⟩
  · rintro _ _ ⟨z,w,rfl⟩ ⟨z',w',rfl⟩
    exact ⟨z-z',w-w', by push_cast; ring⟩
  · intro j hj
    obtain ⟨z,hz⟩ := D.early_whole (j-D.t) (by omega)
    exact ⟨0,z, by rw [hz]; simp [mul_comm]⟩

private theorem early_quadratic :
    ∀ j < 3*D.t, ∃ z w v : ℤ, D.b j = (z : ℝ) + w * D.a + v * D.a ^ 2 := by
  refine D.coeff_closed (P := fun x => ∃ z w v : ℤ, x = (z : ℝ) + w * D.a + v * D.a ^ 2)
    ?_ ?_ ?_
  · exact fun z => ⟨z,0,0, by simp⟩
  · rintro _ _ ⟨z,w,v,rfl⟩ ⟨z',w',v',rfl⟩
    exact ⟨z-z',w-w',v-v', by push_cast; ring⟩
  · intro j hj
    obtain ⟨z,w,hzw⟩ := D.early_linear (j-D.t) (by omega)
    exact ⟨0,z,w, by rw [hzw]; push_cast; ring⟩

theorem avoid (hf : D.Free) {j : ℤ} (h : j < 3*D.t) (c : ℤ) :
    D.a * ((c : ℝ) + D.b j) ≠ 1 := by
  obtain ⟨z,w,v,he⟩ := D.early_quadratic j h
  rw [he]
  simpa only [Int.cast_add, add_assoc] using hf (c+z) w v

private theorem whole_scaled {x : ℝ} (hx : Whole x) (n k : ℕ) :
    Whole (x * (n : ℝ) ^ k) := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z * (n : ℤ) ^ k, by simp⟩

/-- Each extra step of the recurrence needs at most one factor of n. -/
private theorem bounded_denominators {n : ℕ} (h : D.a * (n : ℝ) = 1) (k : ℕ) :
    ∀ j : ℤ, j < k → Whole (D.b j * (n : ℝ) ^ k) := by
  induction k with
  | zero =>
    intro j hj
    exact ⟨0, by simp [D.neg j (by omega)]⟩
  | succ k ih =>
    refine D.coeff_closed (P := fun x => Whole (x * (n : ℝ) ^ (k+1))) ?_ ?_ ?_
    · exact fun z => whole_scaled ⟨z,rfl⟩ _ _
    · intro x y hx hy
      rw [sub_mul]
      exact whole_sub hx hy
    · intro j hj
      have := D.hr
      have := D.ht
      rw [pow_succ', mul_mul_mul_comm, h, one_mul]
      exact ih (j-D.t) (by omega)

/-- A common denominator for the second factor also clears the light
contribution at every total, by subtracting all the unit contributions. -/
private theorem clear_light {n k : ℕ} (hk : ∀ j, Whole (D.b j * (n : ℝ) ^ k)) (j : ℤ) :
    Whole (D.a * D.b j * (n : ℝ) ^ k) := by
  have h := sub_sum_closed whole_sub (range (D.p+1))
    (fun i => D.b (j+D.t-D.u i) * (n : ℝ) ^ k)
    (whole_scaled (D.whole_mass (j+D.t)) n k) (fun _ _ => hk _)
  rw [mass, add_mul, Finset.sum_mul, add_sub_cancel_left, add_sub_cancel_right] at h
  exact h

/-- Descent on a common denominator removes every factor of n. -/
private theorem descend {n : ℕ} (h : D.a * (n : ℝ) = 1) (k : ℕ)
    (hk : ∀ j, Whole (D.b j * (n : ℝ) ^ k)) : Whole D.a := by
  induction k with
  | zero => simpa [D.b0] using D.clear_light hk 0
  | succ k ih =>
    apply ih
    intro j
    have hs := D.clear_light hk j
    rw [pow_succ', mul_mul_mul_comm, h, one_mul] at hs
    exact hs

theorem no_reciprocal (n : ℕ) (hn : 1 < n) : D.a * (n : ℝ) ≠ 1 := by
  intro h
  obtain ⟨N,hN⟩ := D.finite
  have ha : Whole D.a := by
    apply D.descend h (N.toNat+1)
    intro j
    by_cases hj : j ≤ N
    · exact D.bounded_denominators h _ j (by omega)
    · exact ⟨0, by simp [hN j (by omega)]⟩
  obtain ⟨z,hz⟩ := ha
  have hp : (0 : ℝ) < z := hz ▸ D.ha
  have hz' : (1 : ℝ) ≤ z := by
    have hi : 0 < z := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ z by omega)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  rw [hz] at h
  exact (mul_lt_mul_of_pos_left hn' hp).not_ge (by rw [h, mul_one]; exact hz')

end Letac.One
