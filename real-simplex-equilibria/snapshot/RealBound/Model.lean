import Mathlib

/-! # Coordinates of the positive embedding -/
noncomputable section
namespace «GL».Excess
open Finset
variable {k n : ℕ}

abbrev Slot (k : ℕ) := Option (Fin k) × Bool
abbrev DataIx (k n : ℕ) := Fin k × Fin n
abbrev Types (k n : ℕ) := Slot k ⊕ DataIx k n
abbrev Vec (k n : ℕ) := Types k n → ℝ
def G (k : ℕ) : ℝ := 2*((k:ℝ)+1)
def N (k n : ℕ) : ℝ := (Fintype.card (DataIx k n) : ℝ)
def Z (k n : ℕ) : ℝ := G k + 1/(100*N k n)
def weight (i : Types k n) : ℝ :=
  (match i with
  | .inl _ => (1:ℝ)
  | .inr _ => 1/(100*(N k n)^2)) / Z k n
def mass (x : Vec k n) := ∑ i, weight i * x i
def left (x : Vec k n) (j : Option (Fin k)) := x (.inl (j,true))
def right (x : Vec k n) (j : Option (Fin k)) := x (.inl (j,false))
def gap (x : Vec k n) (j : Fin k) := (left x (some j) + right x (some j)) - (left x none + right x none)
def entry (x : Vec k n) (p : DataIx k n) := x (.inr p)
def guards (x : Vec k n) := ∑ j, (left x j + right x j)
def total (x : Vec k n) := guards x + (∑ p, entry x p)/(100*N k n^2)

theorem npos [NeZero k] [NeZero n] : 0 < N k n := by
  unfold N
  exact_mod_cast Fintype.card_pos

theorem zpos [NeZero k] [NeZero n] : 0 < Z k n := by
  have := npos (k:=k) (n:=n)
  unfold Z G
  positivity

theorem weight_pos [NeZero k] [NeZero n] (i : Types k n) : 0 < weight i := by
  have := npos (k:=k) (n:=n)
  apply div_pos _ zpos
  cases i <;> dsimp only <;> positivity

theorem unit_mass [NeZero k] [NeZero n] (x : Vec k n) :
    mass x = 1 ↔ total x = Z k n := by
  unfold mass weight
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, div_eq_iff (zpos (k:=k) (n:=n)).ne', one_mul, Fintype.sum_sum_type]
  simp only [one_mul, ← sum_div, Fintype.sum_prod_type (f := fun a : Slot k => x (.inl a)),
    Fintype.sum_bool, one_div, inv_mul_eq_div]
  rfl

theorem vec_ext {x x' : Vec k n} (hl : ∀ j, left x j = left x' j)
    (hr : ∀ j, right x j = right x' j) (he : ∀ j, entry x j = entry x' j) :
    x = x' := by
  funext i
  rcases i with ⟨j,_|_⟩|p
  · exact hr j
  · exact hl j
  · exact he p

end «GL».Excess
