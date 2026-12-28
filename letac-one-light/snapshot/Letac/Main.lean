module
public import Letac.Product
public import Letac.AP.Finish
public import Letac.Unique

/-!
Main consequences for independent random variables. The hypotheses use
maximal probabilities on the given support. No spacing, orientation,
degree or small-coefficient assumption occurs in these statements.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset Polynomial

def Die.maxima (A : Die) := A.s.filter fun i => ∀ j ∈ A.s, A.w j ≤ A.w i

def Die.oneLight (A : Die) : Prop := ∃! i, i ∈ A.s ∧ i ∉ A.maxima

def Die.symmetricMax (A : Die) : Prop := ∃ c : ℤ, ∀ i ∈ A.maxima, c-i ∈ A.maxima

def Die.indicator (A : Die) : Polynomial ℤ :=
  ∑ i ∈ A.maxima, X ^ (i-A.base).toNat

variable {A B : Die}

theorem Flat.maxima_eq (h : Flat A B) : A.maxima = A.units := by
  ext i
  rw [Die.maxima, mem_filter, Die.mem_units]
  refine and_congr_right fun hi => ?_
  have h0 := A.pos _ A.base_mem
  have hm (j : ℤ) (hj : j ∈ A.s) : A.w j ≤ A.w A.base :=
    (div_le_one h0).mp (h.normalize.left_le hj)
  constructor
  · intro he
    exact (div_eq_one_iff_eq h0.ne').mpr (le_antisymm (hm i hi) (he _ A.base_mem))
  · intro he j hj
    exact (hm _ hj).trans_eq ((div_eq_one_iff_eq h0.ne').mp he).symm

theorem Flat.maximal_model (h : Flat A B) (hl : A.oneLight) :
    ∃ W : Weak, W.p+1 = A.maxima.card ∧
      A.maxima = (range (W.p+1)).image (fun i => A.base + W.u i) := by
  unfold Die.oneLight at hl
  rw [h.maxima_eq] at hl ⊢
  have he : ∃! i, i ∈ A.s ∧ A.x i < 1 := by
    have hx (i : ℤ) : (i ∈ A.s ∧ i ∉ A.units) ↔ (i ∈ A.s ∧ A.x i < 1) := by
      refine and_congr_right fun hi => ?_
      rw [Die.mem_units, and_iff_right hi]
      exact (h.normalize.left_le hi).lt_iff_ne.symm
    simp_rw [← hx]
    exact hl
  obtain ⟨W,hw,-,hu,-⟩ := h.exists_weak_of_unique he
  exact ⟨W,hw,hu⟩

/-- The unit indicator factors into geometric series with strictly separated
strides. All lengths are at least two and all strides are positive. -/
theorem Flat.factor_maxima (h : Flat A B) (hl : A.oneLight) :
    ∃! ds : List Digit, 2 ≤ ds.length ∧ ds.IsChain separated ∧
      (ds.map Digit.len).prod = A.maxima.card ∧ A.indicator = (ds.map Digit.poly).prod := by
  obtain ⟨W,hw,hu⟩ := h.maximal_model hl
  have hn (i : ℕ) (hi : i ≤ W.p) : 0 ≤ W.u i := by
    rcases Nat.eq_zero_or_pos i with he|he
    · rw [he,W.u0]
    · simpa [W.u0] using (W.inc he hi).le
  obtain ⟨d,ds,-,hstop,hc',hl',he⟩ := W.layers.factor hn
  have hlen : 2 ≤ (d::ds).length := by
    cases ds with
    | nil => exact (W.no_ap (hstop rfl)).elim
    | cons e es => simp
  have hinj : Set.InjOn (fun i => A.base + W.u i) ↑(range (W.p+1)) := by
    intro i hi j hj hq
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp at hq
    rcases lt_trichotomy i j with ht|ht|ht
    · have := W.inc ht hj'; omega
    · exact ht
    · have := W.inc ht hi'; omega
  have hpoly : A.indicator = ((d::ds).map Digit.poly).prod := by
    rw [Die.indicator,hu,sum_image hinj]
    simpa only [add_sub_cancel_left] using he
  refine ⟨d::ds,⟨hlen,hc',hl'.trans hw,hpoly⟩,?_⟩
  intro es hs
  exact Digit.unique hs.2.1 hc' (hs.2.2.2.symm.trans hpoly)

theorem Flat.no_prime_maxima {A B : Die} (h : Flat A B) (hl : A.oneLight) : ¬A.maxima.card.Prime := by
  intro hp
  obtain ⟨W,hw,-⟩ := h.maximal_model hl
  rw [← hw] at hp
  have he := W.layers.prime hp
  apply W.no_ap
  intro i hi
  induction i with
  | zero => simpa using W.u0
  | succ i ih => rw [he i hi,ih (by omega),Nat.cast_succ,add_mul,one_mul]

namespace FinitePMF
variable {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}

/-- The support may contain arbitrary gaps. Symmetry of the unit
labels follows from the hypotheses on the laws and is proved internally. -/
theorem Independent.factor_maxima (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) :
    ∃! ds : List Digit, 2 ≤ ds.length ∧ ds.IsChain separated ∧
      (ds.map Digit.len).prod = P.toDie.maxima.card ∧
      P.toDie.indicator = (ds.map Digit.poly).prod :=
  (h.uniformSum_iff_flat.mp hu).factor_maxima hl

/-- Therefore a prime number of maxima is impossible. -/
theorem Independent.no_prime_maxima (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) :
    ¬ P.toDie.maxima.card.Prime :=
  (h.uniformSum_iff_flat.mp hu).no_prime_maxima hl

/-- The conclusion is about the number of *most likely* labels on one die. -/
theorem Independent.composite_maxima (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hl : P.toDie.oneLight) :
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ P.toDie.maxima.card = i*j := by
  obtain ⟨ds,⟨hlen,-,hc,-⟩,-⟩ := h.factor_maxima hu hl
  match ds with
  | [] => simp at hlen
  | [_] => simp at hlen
  | d::e::es =>
    have hp : 0 < (es.map Digit.len).prod := by
      clear hlen hc
      induction es with
      | nil => simp
      | cons f fs ih =>
        rw [List.map_cons,List.prod_cons]
        exact Nat.mul_pos (lt_of_lt_of_le (by decide) f.hlen) ih
    refine ⟨d.len,e.len*(es.map Digit.len).prod,d.hlen,?_,hc.symm⟩
    exact e.hlen.trans (Nat.le_mul_of_pos_right _ hp)

end FinitePMF
end Letac
