import RealBound.Model
import RealBound.Grid

/-! # Normalized eigenray equations -/
noncomputable section
namespace «GL».Excess
variable {k n : ℕ}

def Good (δ D : ℝ) (x : Vec k n) : Prop :=
  (∀ i, 0 < x i) ∧ total x = Z k n ∧
  (∀ j, D * left x j = 1 - 2 * left x j * right x j) ∧
  (∀ j, D * right x j = 1 - 2 * left x j * right x j) ∧
  (∀ p, (entry x p - 1)^2 - δ*test p.2 (gap x p.1) 1 = D * entry x p)

def Rays (k n : ℕ) (δ : ℝ) := {x : Vec k n // ∃ D : ℝ, Good δ D x}

def correction (δ : ℝ) (x : Vec k n) : Types k n → ℝ
  | .inl (j,_) => mass x ^ 2 - 2 * left x j * right x j
  | .inr p => (entry x p - mass x)^2 - δ * test p.2 (gap x p.1) (mass x)

theorem good_iff [NeZero k] [NeZero n] (δ D : ℝ) (x : Vec k n) :
    Good δ D x ↔ (∀ i, 0 < x i) ∧ mass x = 1 ∧ ∀ i, correction δ x i = D * x i := by
  rw [Good, ← unit_mass]
  refine and_congr_right fun _ => and_congr_right fun hm => ?_
  constructor
  · rintro ⟨hl,hr,he⟩ (⟨j,b⟩|p)
    · rw [correction, hm, one_pow]
      cases b
      · exact (hr j).symm
      · exact (hl j).symm
    · rw [correction, hm]
      exact he p
  intro h
  refine ⟨fun j => ?_, fun j => ?_, fun p => ?_⟩
  · simpa only [correction,hm,one_pow] using (h (.inl (j,true))).symm
  · simpa only [correction,hm,one_pow] using (h (.inl (j,false))).symm
  · simpa only [correction,hm] using h (.inr p)
end «GL».Excess
