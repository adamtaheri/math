import Bridge.Hit
import RealBound.LiftRay
import RealBound.ZeroFinite
import RealBound.OffUse
import RealBound.Tensor
import RealBound.Lower

/-! # Splitting all positive eigenrays by level -/
noncomputable section
namespace «GL».Excess
open Unrestricted
variable {k n : ℕ} {δ ε : ℝ}
theorem size (k n : ℕ) : Fintype.card (Types k n) = k*(n+2)+2 := by
  simp [Types,Slot,DataIx]
  ring

theorem rays_finite (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/4) :
    Finite (Rays k n δ) := by
  have h : {x : Vec k n | ∃ D, Good δ D x}.Finite := by
    apply ((zero_finite hk hn hd).union (other_finite hk hn hd hu)).subset
    rintro x ⟨D,hx⟩
    by_cases hD : D=0
    · exact Or.inl (hD ▸ hx)
    exact Or.inr ⟨D,hD,hx⟩
  exact h.to_subtype

theorem partition (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/4) :
    Nat.card (Rays k n δ) = Nat.card {x : Vec k n // Good δ 0 x} +
      Nat.card {x : Vec k n // ∃ D : ℝ, D ≠ 0 ∧ Good δ D x} := by
  let A := {x : Vec k n | Good δ 0 x}
  let B := {x : Vec k n | ∃ D : ℝ, D ≠ 0 ∧ Good δ D x}
  have he : {x : Vec k n | ∃ D, Good δ D x} = A ∪ B := by
    ext x
    constructor
    · rintro ⟨D,hx⟩
      by_cases h : D=0
      · subst D; exact Or.inl hx
      exact Or.inr ⟨D,h,hx⟩
    rintro (h|⟨D,_,h⟩)
    · exact ⟨0,h⟩
    exact ⟨D,h⟩
  have hdis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro x h ⟨D,hD,hx⟩
    have e := (hx.2.2.1 none).trans (h.2.2.1 none).symm
    exact hD (mul_right_cancel₀ (show left x none ≠ 0 from (hx.1 _).ne') e)
  change Nat.card ↥{x : Vec k n | ∃ D, Good δ D x} = Nat.card ↥A + Nat.card ↥B
  rw [he,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact Set.ncard_union_eq hdis (zero_finite hk hn hd) (other_finite hk hn hd hu)

theorem tensor_rays (k n : ℕ) [NeZero k] [NeZero n] :
    ∃ (δ : ℝ) (C : Types k n → Types k n → Types k n → ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ i j l, 0 < C i j l) ∧ Nonempty (Rays k n δ ≃ {x // ray C weight x}) := by
  obtain ⟨δ,K,C,hd,hu,hc,he⟩ := Tensor.realize k n
  have H (x : Vec k n) : (∃ D, Good δ D x) ↔ ray C weight x := by
    constructor
    · rintro ⟨D,h⟩
      obtain ⟨hp,hm,hi⟩ := (good_iff δ D x).mp h
      refine ⟨hp,hm,D+K,fun i => ?_⟩
      rw [he,hm,hi]; ring
    rintro ⟨hp,hm,r,hr⟩
    have hx : mass x = 1 := hm
    refine ⟨r-K,(good_iff _ _ _).mpr ⟨hp,hx,fun i => ?_⟩⟩
    have h := hr i
    rw [he,hx] at h
    linear_combination h
  exact ⟨δ,C,hd,hu,hc,⟨Equiv.subtypeEquiv (Equiv.refl _) H⟩⟩

theorem law_rays (hk : 1 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) :
    ∃ (δ : ℝ) (L : Law (Types k n) (Fin 2)), 0 < δ ∧ δ ≤ 1/4 ∧ Witness L ε ∧
      Nonempty (Rays k n δ ≃ L.Upper) ∧
      Nonempty (L.Upper ≃ {C // GeneralInverse L C}) := by
  letI : NeZero k := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨δ,C,hd,hu,hc,⟨e⟩⟩ := tensor_rays k n
  obtain ⟨f⟩ := many hk hn hd hu
  let y := f (Classical.arbitrary (Key k n))
  let x := e ⟨y.val,0,y.property⟩
  obtain ⟨L,hw,⟨u⟩⟩ := ray_binary C hc weight weight_pos ⟨x.val,x.property⟩ hε
  have hm := hw.2.1.trans_le (min_le_right _ _)
  let g := ((L.inverseHomeomorph hm).trans (L.actualInverses hm)).trans
    (general_homeomorph L hm).symm
  exact ⟨δ,L,hd,hu,hw,⟨e.trans u⟩,⟨g.toEquiv⟩⟩
end «GL».Excess
