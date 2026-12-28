import Transmission

/-!
Split types into positive, uniformly weighted copies. Summing over the
copies of each type recovers the original frequencies. After one iteration
each fibre is uniform, so splitting introduces no additional fixed points.

This argument adapts fibre summation from the earlier positive tensor construction.
The maps here are frequency recursions, with stochastic columns.
-/
noncomputable section
namespace Transmission
open Finset «GL».Excess

variable {I J : Type} [Fintype I] [Fintype J]

namespace Pad
variable [DecidableEq I]

private def mult (p : J → I) (i : I) : ℝ :=
  ((univ.filter fun a => p a = i).card : ℝ)

omit [Fintype I] in
private lemma mult_pos {p : J → I} (hp : Function.Surjective p) (i : I) :
    0 < mult p i := by
  obtain ⟨a,rfl⟩ := hp i
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

private def collapse (p : J → I) (x : J → ℝ) (i : I) : ℝ :=
  ∑ a ∈ univ.filter (fun a => p a = i), x a

private def distribute (p : J → I) (u : I → ℝ) (a : J) : ℝ :=
  u (p a) / mult p (p a)

omit [Fintype I] in
private lemma inverse {p : J → I} (hp : Function.Surjective p) (u : I → ℝ) :
    collapse p (distribute p u) = u := by
  funext i
  calc
    _ = ∑ a ∈ univ.filter (fun a => p a = i), u i / mult p i := by
      apply sum_congr rfl
      intro a ha
      rw [distribute,(mem_filter.mp ha).2]
    _ = u i := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ (u i) (mult_pos hp i).ne'

private lemma collapse_sum (p : J → I) (x : J → ℝ) :
    (∑ i, collapse p x i) = ∑ a, x a := by
  unfold collapse
  exact sum_fiberwise univ p x

private lemma distribute_sum {p : J → I} (hp : Function.Surjective p) (u : I → ℝ) :
    (∑ a, distribute p u a) = ∑ i, u i := by
  rw [← collapse_sum p, inverse hp]

private lemma collect (p : J → I) (x : J → ℝ) (f : I → ℝ) :
    (∑ a, f (p a) * x a) = ∑ i, f i * collapse p x i := by
  rw [← sum_fiberwise univ p]
  apply sum_congr rfl
  intro i _
  rw [collapse,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

private lemma collect₂ (p : J → I) (x : J → ℝ) (A : I → I → ℝ) :
    (∑ a, ∑ b, A (p a) (p b) * x a * x b) =
      ∑ i, ∑ j, A i j * collapse p x i * collapse p x j := by
  calc
    _ = ∑ a, ∑ j, A (p a) j * x a * collapse p x j :=
      sum_congr rfl fun a _ => collect p x (fun j => A (p a) j * x a)
    _ = _ := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul, ← sum_mul]
      exact congrArg (· * collapse p x j) (collect p x (fun i => A i j))

private theorem split (P : Model I) {p : J → I} (hp : Function.Surjective p) :
    ∃ Q : Model J, (∀ a b, Q.W a b = P.W (p a) (p b)) ∧
      Nonempty (↥P.fixed ≃ ↥Q.fixed) := by
  let Q : Model J := {
    W := fun a b => P.W (p a) (p b)
    T := fun c a b => distribute p (fun i => P.T i (p a) (p b)) c
    fitness_pos := fun a b => P.fitness_pos _ _
    transmission_pos := fun c a b => div_pos (P.transmission_pos _ _ _) (mult_pos hp _)
    fitness_symmetric := fun a b => P.fitness_symmetric _ _
    transmission_symmetric := fun c a b => by rw [distribute,distribute,P.transmission_symmetric]
    stochastic := fun a b => by rw [distribute_sum hp,P.stochastic]
  }
  have hg (x : J → ℝ) : Q.g x = distribute p (P.g (collapse p x)) := by
    funext c
    have hm : Q.mean x = P.mean (collapse p x) := collect₂ p x P.W
    have hn : (∑ a, ∑ b, Q.T c a b * Q.W a b * x a * x b) =
        (∑ i, ∑ j, P.T (p c) i j * P.W i j * collapse p x i * collapse p x j) /
          mult p (p c) := by
      rw [← collect₂ p x (fun i j => P.T (p c) i j * P.W i j)]
      simp only [Q,distribute,div_mul_eq_mul_div,← sum_div]
    rw [Model.g, hn, hm, distribute, Model.g]
    exact div_right_comm _ _ _
  have h₁ (u : I → ℝ) (hu : u ∈ P.fixed) : distribute p u ∈ Q.fixed := by
    constructor
    · exact ⟨fun a => div_nonneg (hu.1.1 _) (mult_pos hp _).le,
        (distribute_sum hp u).trans hu.1.2⟩
    rw [hg, inverse hp, hu.2]
  have h₂ (x : J → ℝ) (hx : x ∈ Q.fixed) : collapse p x ∈ P.fixed := by
    constructor
    · exact ⟨fun i => sum_nonneg fun a _ => hx.1.1 a,(collapse_sum p x).trans hx.1.2⟩
    have e := congrArg (collapse p) hx.2
    rwa [hg, inverse hp] at e
  refine ⟨Q, fun _ _ => rfl, ⟨{
    toFun := fun u => ⟨distribute p u.val,h₁ _ u.property⟩
    invFun := fun x => ⟨collapse p x.val,h₂ _ x.property⟩
    left_inv := fun u => Subtype.ext (inverse hp _)
    right_inv := ?_
  }⟩⟩
  intro x
  apply Subtype.ext
  change distribute p (collapse p x.val) = x.val
  have e := x.property.2
  rwa [hg, (h₂ _ x.property).2] at e

end Pad

/-- Split an arbitrary positive model to any larger finite set of types.
Strictly positive stochastic transmission and parent symmetry are preserved.
If the original fitnesses are all one, so are the new ones. -/
theorem split_types [Nonempty I] (P : Model I)
    (hcard : Fintype.card I ≤ Fintype.card J) :
    ∃ Q : Model J, ((∀ i j, P.W i j = 1) → (∀ a b, Q.W a b = 1)) ∧
      Nonempty (↥P.fixed ≃ ↥Q.fixed) := by
  classical
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨Q,hw,e⟩ := Pad.split P (Function.leftInverse_invFun s.injective).surjective
  exact ⟨Q,fun h a b => (hw a b).trans (h _ _),e⟩

end Transmission

namespace Transmission
open «GL».Excess

private theorem pad_size {d k : ℕ} (hk : k = (d-3)/26) (hd : 29 ≤ d) :
    ∃ n : ℕ, 24 ≤ n ∧ k * (n + 2) + 3 ≤ d ∧ d-1 ≤ k * (n + 2) + k + 1 := by
  have hk' : 0 < k := by omega
  have hb : 26 * k ≤ d-3 := by omega
  let q := (d-3)/k
  have hq : 26 ≤ q := (Nat.le_div_iff_mul_le hk').mpr hb
  have hl : k*q ≤ d-3 := Nat.mul_div_le _ _
  have hu : d-3 < k*q + k := by
    have e := Nat.mod_add_div (d-3) k
    have hm := Nat.mod_lt (d-3) hk'
    unfold q
    omega
  refine ⟨q-2, by omega, ?_⟩
  rw [Nat.sub_add_cancel (show 2 ≤ q by omega)]
  omega

private theorem pad_count {n k d : ℕ} (hk : 1 ≤ k) (hn : 24 ≤ n)
    (hd : d-1 ≤ k * (n + 2) + k + 1) :
    let c := 2 * (n * 2^(n-1))^k + (2^(k*n)-1)
    2 * (24 * 2^23)^k ≤ c ∧ 3^k * 2^(d-1) ≤ 2^k * c ∧ 2^(d-1) < c := by
  intro c
  have hm : 3 * 2^(n+2) ≤ n * 2^(n-1) := by
    rw [show n+2 = 3+(n-1) by omega, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  have hmain : 2 * (3 * 2^(n+2))^k ≤ c :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)).trans (Nat.le_add_right _ _)
  have hratio : 3^k * 2^(d-1) ≤ 2^k * c := by
    calc
      _ ≤ 3^k * 2^(k*(n+2)+k+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
      _ = 2^k * (2 * (3 * 2^(n+2))^k) := by
        rw [pow_add, pow_add, mul_comm k (n+2), pow_mul, mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hmain
  refine ⟨?_, hratio, ?_⟩
  · apply le_trans _ hmain
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [show 24 * 2^23 = 3 * 2^26 by decide]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by decide) (by omega)) (by positivity)) hratio

/-- On any set of d ≥ 29 types, the constant-fitness family gives exponential
amplification. The model for each d simultaneously satisfies both bounds.
The second bound is a factor of at least (3/2)^⌊(d-3)/26⌋ over 2^(d-1). -/
theorem flat_padded {Y : Type} [Fintype Y] {d : ℕ} (hY : Fintype.card Y = d)
    (hd : 29 ≤ d)
    (family : ∀ k n : ℕ, 1 ≤ k → 2 ≤ n →
      ∃ P : Model (Option (Types k n)), (∀ i j, P.W i j = 1) ∧ P.fixed.Finite ∧
        Nat.card ↥P.fixed = 2 * (n * 2^(n-1))^k + (2^(k*n)-1)) :
    ∃ Q : Model Y, (∀ a b, Q.W a b = 1) ∧ Q.fixed.Finite ∧ isolated Q.fixed ∧
      (∀ x ∈ Q.fixed, ∀ i, 0 < x i) ∧
      2 * (24 * 2^23)^((d-3)/26) ≤ Nat.card ↥Q.fixed ∧
      3^((d-3)/26) * 2^(d-1) ≤ 2^((d-3)/26) * Nat.card ↥Q.fixed ∧
      2^(d-1) < Nat.card ↥Q.fixed := by
  let k := (d-3)/26
  have hk : 1 ≤ k := by unfold k; omega
  obtain ⟨n,hn,hle,hu⟩ := pad_size (k:=k) rfl hd
  obtain ⟨P,hw,hf,hc⟩ := family k n hk (by omega)
  have hs : Fintype.card (Option (Types k n)) ≤ Fintype.card Y := by
    rw [Fintype.card_option,size,hY]
    omega
  obtain ⟨Q,hW,⟨e⟩⟩ := split_types P hs
  haveI : Finite ↥P.fixed := hf.to_subtype
  haveI : Finite ↥Q.fixed := Finite.of_equiv _ e
  refine ⟨Q,hW hw,Set.toFinite _,finite_isolated (Set.toFinite _),
    fun _ hx => Q.fixed_interior hx,?_⟩
  rw [← Nat.card_congr e, hc]
  exact pad_count hk hn hu

end Transmission

#print axioms Transmission.split_types
#print axioms Transmission.flat_padded
