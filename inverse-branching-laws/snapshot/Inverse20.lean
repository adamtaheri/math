import RealBound.Parts
import RealBound.ZeroExact
import RealBound.OffExact
import RealBound.Clone

/-! # A binary law on twenty labelled types -/
noncomputable section
namespace «GL».Excess
open Unrestricted
variable {ε : ℝ}

/-- Counts on labelled types, with arbitrary candidate count laws. -/
def attainable (ε : ℝ) (d : ℕ) : Set ℕ :=
  {m | ∃ L : Law (Fin d) (Fin 2), Witness L ε ∧
    Finite {C // GeneralInverse L C} ∧ Nat.card {C // GeneralInverse L C} = m}

/-- The case of a single block with sixteen data coordinates and four guards. -/
theorem count20 (hε : 0 < ε) : 1114111 ∈ attainable ε 20 := by
  have hk : 1 ≤ (1 : ℕ) := le_rfl
  have hn : 2 ≤ (16 : ℕ) := by decide
  obtain ⟨δ,L,hd,hu,hw,⟨e⟩,⟨g⟩⟩ := law_rays hk hn hε
  letI := rays_finite hk hn hd hu
  letI : Finite L.Upper := Finite.of_injective e.symm e.symm.injective
  have hf : Finite {C // GeneralInverse L C} := Finite.of_injective g.symm g.symm.injective
  have hc : Nat.card L.Upper = 1114111 := by
    rw [← Nat.card_congr e, partition hk hn hd hu, zero_count hk hn hd hu, other_count hk hn hd hu]
    decide
  obtain ⟨M,hM,hm,hm'⟩ := clone_binary (J:=Fin 20) L hw hf (by
    rw [size, Fintype.card_fin])
  exact ⟨M, hM, hm, hm'.trans ((Nat.card_congr g.symm).trans hc)⟩

/-- The same result with the positive masses and common row mean explicit. -/
theorem inverse20 (hε : 0 < ε) :
    ∃ L : Law (Fin 20) (Fin 2), Witness L ε ∧ 0 < L.b ∧
      (∀ i w, 0 < L.p i w) ∧ (∀ i, L.b + ∑ w, L.p i w = 1) ∧
      (∀ i, ∑ j, L.mean i j = 2 * (1 - L.b)) ∧ 2 * (1 - L.b) < min ε 1 ∧
      Finite {C // GeneralInverse L C} ∧ Nat.card {C // GeneralInverse L C} = 1114111 := by
  obtain ⟨L,hw,hf,hc⟩ := count20 hε
  refine ⟨L, hw, L.bpos, L.pos, fun i => ?_, fun i => ?_, ?_, hf, hc⟩
  · convert L.prob i using 4
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using L.sum_mean i
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using hw.2.1

end «GL».Excess
