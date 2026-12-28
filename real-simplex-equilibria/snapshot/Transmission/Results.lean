import Transmission.Lift
import Transmission.Pad
import Transmission.Damping

/-! # Constant fitness, arbitrary symmetric transmission -/

noncomputable section
namespace Transmission
open «GL».Excess

theorem neutral_family (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ Q : Model (Option (Types k n)), (∀ i j, Q.W i j = 1) ∧ Q.fixed.Finite ∧
      Nat.card ↥Q.fixed = 2 * (n * 2^(n-1))^k + (2^(k*n)-1) := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨_,P,hf,_,_,hc⟩ := exact_counts hk hn
  obtain ⟨Q,hw,⟨f⟩⟩ := Lift.remove_selection P
  haveI : Finite ↥P.fixed := hf.to_subtype
  haveI : Finite ↥Q.fixed := Finite.of_equiv _ f
  exact ⟨Q,hw,Set.toFinite _, (Nat.card_congr f).symm.trans hc⟩

/-- Constant fitness on precisely 21 types. -/
theorem neutral21 :
    Fintype.card (Option (Types 1 16)) = 21 ∧
    ∃ Q : Model (Option (Types 1 16)), (∀ i j, Q.W i j = 1) ∧
      Q.fixed.Finite ∧ isolated Q.fixed ∧ (∀ x ∈ Q.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥Q.fixed = 1114111 ∧ 2^20 < Nat.card ↥Q.fixed := by
  obtain ⟨Q,hw,hf,hc⟩ := neutral_family 1 16 le_rfl (by decide)
  refine ⟨by rw [Fintype.card_option,size],Q,hw,hf,finite_isolated hf,
    fun _ hx => Q.fixed_interior hx, ?_⟩
  rw [hc]
  decide

/-- Surpass 2^(d-1) for all d ≥ 21 and even 2^d for all d ≥ 37. -/
theorem neutral_all {d : ℕ} (hd : 21 ≤ d) :
    Fintype.card (Option (Types 1 (d-5))) = d ∧
    ∃ Q : Model (Option (Types 1 (d-5))), (∀ i j, Q.W i j = 1) ∧
      Q.fixed.Finite ∧ isolated Q.fixed ∧ (∀ x ∈ Q.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥Q.fixed = (d-4)*2^(d-5) - 1 ∧ 2^(d-1) < Nat.card ↥Q.fixed ∧
      (37 ≤ d → 2^d < Nat.card ↥Q.fixed) := by
  haveI : NeZero (d-5) := ⟨by omega⟩
  obtain ⟨_,P,hf,_,_,hc,_⟩ := every_dimension (d:=d-1) (by omega)
  have h : Nat.card ↥P.fixed = (d-4)*2^(d-5)-1 := by
    rw [hc,show d-1-4 = d-5 by omega, show d-1-3 = d-4 by omega]
  obtain ⟨Q,hw,⟨f⟩⟩ := Lift.remove_selection P
  haveI : Finite ↥P.fixed := hf.to_subtype
  haveI : Finite ↥Q.fixed := Finite.of_equiv _ f
  refine ⟨by rw [Fintype.card_option,size]; omega,Q,hw,Set.toFinite _,
    finite_isolated (Set.toFinite _),fun _ hx => Q.fixed_interior hx,?_⟩
  rw [← Nat.card_congr f, h]
  have h2 : 2 ≤ 2^(d-5) := Nat.le_self_pow (by omega) 2
  refine ⟨rfl,?_,?_⟩
  · have ha : 2^(d-1) = 16 * 2^(d-5) := by
      rw [show 16 = 2^4 by decide, ← pow_add,show 4+(d-5)=d-1 by omega]
    have := Nat.mul_le_mul_right (2^(d-5)) (show 17 ≤ d-4 by omega)
    omega
  · intro hh
    have ha : 2^d = 32 * 2^(d-5) := by
      rw [show 32 = 2^5 by decide, ← pow_add,show 5+(d-5)=d by omega]
    have := Nat.mul_le_mul_right (2^(d-5)) (show 33 ≤ d-4 by omega)
    omega

theorem neutral_amplified {Y : Type} [Fintype Y] {d : ℕ} (hY : Fintype.card Y = d)
    (hd : 29 ≤ d) :
    ∃ Q : Model Y, (∀ a b, Q.W a b = 1) ∧ Q.fixed.Finite ∧ isolated Q.fixed ∧
      (∀ x ∈ Q.fixed, ∀ i, 0 < x i) ∧
      2 * (24 * 2^23)^((d-3)/26) ≤ Nat.card ↥Q.fixed ∧
      3^((d-3)/26) * 2^(d-1) ≤ 2^((d-3)/26) * Nat.card ↥Q.fixed ∧
      2^(d-1) < Nat.card ↥Q.fixed := flat_padded hY hd neutral_family

theorem pageRank_family {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    let J := Option (Option (Types k n))
    Fintype.card J = k*(n+2)+4 ∧
    ∃ (R : Tensor J) (v : J → ℝ),
      (∀ i j l, 0 < R i j l) ∧ (∀ i j l, R i j l = R i l j) ∧
      (∀ j l, ∑ i, R i j l = 1) ∧ v ∈ simplex J ∧ (∀ i, 0 < v i) ∧
      (pageRank θ R v).Finite ∧ isolated (pageRank θ R v) ∧
      (∀ x ∈ pageRank θ R v, ∀ i, 0 < x i) ∧
      Nat.card ↥(pageRank θ R v) = 2 * (n * 2^(n-1))^k + (2^(k*n)-1) := by
  intro J
  obtain ⟨Q,hw,hf,hc⟩ := neutral_family k n hk hn
  refine ⟨by unfold J; rw [Fintype.card_option,Fintype.card_option,size],?_⟩
  rw [← hc]
  exact damped_count Q hw hf hθ hθ'

end Transmission
#print axioms Transmission.neutral_family
#print axioms Transmission.neutral21
#print axioms Transmission.neutral_all
#print axioms Transmission.neutral_amplified
#print axioms Transmission.pageRank_family
