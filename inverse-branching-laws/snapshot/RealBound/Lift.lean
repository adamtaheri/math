import Frontier.Construction
import Frontier.Duality
import Mathlib

/-! A reverse reduction from strictly positive quadratic systems to binary laws. -/

noncomputable section
namespace «GL».Excess

open Finset

variable {I : Type} [Fintype I]

namespace Lift

private def quad (C : I → I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, ∑ k, C i j k * x j * x k

private abbrev Roots (C : I → I → I → ℝ) :=
  {x : I → ℝ // (∀ i, 0 < x i) ∧ quad C x = x}

/-- The linear term from translating the quadratic at the all-ones vector. -/
private def deriv (C : I → I → I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := ∑ j, ∑ k, C i j k * (x j + x k)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, add_add_add_comm (x _) (y _) (x _) (y _), mul_add,
      sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring

variable (C : I → I → I → ℝ) (hp : ∀ i j k, 0 < C i j k)
    (hs : ∀ i, ∑ j, ∑ k, C i j k = 1)

private def op (r : ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.id + r • deriv C

private lemma op_apply (r : ℝ) (x : I → ℝ) (i : I) :
    op C r x i = x i + r * deriv C x i := rfl

include hp hs in
private lemma deriv_bound (x : I → ℝ) (M : ℝ) (hx : ∀ j, |x j| ≤ M) (i : I) :
    |deriv C x i| ≤ 2*M := by
  change |∑ j, ∑ k, C i j k * (x j + x k)| ≤ _
  calc
    _ ≤ ∑ j, ∑ k, C i j k * (2*M) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k _
      rw [abs_mul, abs_of_pos (hp i j k)]
      apply mul_le_mul_of_nonneg_left _ (hp i j k).le
      linarith [hx j, hx k, abs_add_le (x j) (x k)]
    _ = _ := by simp only [← sum_mul, hs, one_mul]

variable [Nonempty I]

include hp hs in
private lemma inverse_bound {r : ℝ} (hr : 0 < r) (hu : r < 1/4)
    (x : I → ℝ) (M : ℝ) (hx : ∀ j, |op C r x j| ≤ M) (i : I) :
    |x i| ≤ 2*M := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun k => |x k|) univ_nonempty
  apply (hj i (mem_univ i)).trans
  have hd := deriv_bound C hp hs x |x j| (fun k => hj k (mem_univ k)) j
  have h : |x j| ≤ |op C r x j| + r * |deriv C x j| := by
    have ht := abs_sub (op C r x j) (r * deriv C x j)
    rwa [op_apply, add_sub_cancel_right, abs_mul, abs_of_pos hr, ← op_apply] at ht
  linarith [hx j, mul_le_mul_of_nonneg_left hd hr.le,
    mul_le_mul_of_nonneg_right hu.le (abs_nonneg (x j))]

include hp hs in
private lemma op_injective {r : ℝ} (hr : 0 < r) (hu : r < 1/4) :
    Function.Injective (op C r) := by
  intro x y he
  funext i
  have hv := inverse_bound C hp hs hr hu (x-y) 0 (by simp [he]) i
  simpa [sub_eq_zero] using hv

include hp hs in
private lemma cols {r : ℝ} (hr : 0 < r) (hu : r < 1/4)
    (hl : ∀ i j k, 4*r < C i j k) :
    ∃ V : I → I → I → ℝ, (∀ j k, op C r (V j k) = fun i => C i j k) ∧
      ∀ j k i, 0 < V j k i := by
  have surj := LinearMap.surjective_of_injective (op_injective C hp hs hr hu)
  choose V hV using (fun j k : I => surj (fun i => C i j k))
  refine ⟨V, hV, ?_⟩
  intro j k i
  have h : ∀ a, |op C r (V j k) a| ≤ 1 := by
    intro a
    rw [hV, abs_of_pos (hp a j k)]
    calc
      _ ≤ ∑ b, C a j b :=
        single_le_sum (fun b _ => (hp a j b).le) (mem_univ k)
      _ ≤ ∑ b, ∑ c, C a b c :=
        single_le_sum (fun b _ => sum_nonneg fun c _ => (hp a b c).le) (mem_univ j)
      _ = _ := hs a
  have hd := deriv_bound C hp hs (V j k) _ (inverse_bound C hp hs hr hu (V j k) _ h) i
  have hf := congrFun (hV j k) i
  rw [op_apply] at hf
  linarith [hl i j k, mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) hr.le]

private def shifted (r : ℝ) (x : I → ℝ) : I → ℝ := fun i => 1 + x i/r

private def birth (r : ℝ) (V : I → I → I → ℝ) (i : I) (w : Fin 2 → I) :=
  r * V (w 0) (w 1) i

local instance (priority := high) : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a=b)

private def form (r b : ℝ) (V : I → I → I → ℝ) (q : I → ℝ) (i : I) :=
  b + ∑ w : Fin 2 → I, birth r V i w * monomial q w

omit [Nonempty I] in
private lemma form_eq (r b : ℝ) (V : I → I → I → ℝ) (q : I → ℝ) :
    form r b V q = (fun _ => b) + ∑ j, ∑ k, (r*q j*q k) • V j k := by
  funext i
  simp only [form, Pi.add_apply, sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← (finTwoArrowEquiv I).symm.sum_comp
    (fun w => birth r V i w * monomial q w), Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have he := (finTwoArrowEquiv I).apply_symm_apply (j,k)
  have hj : (finTwoArrowEquiv I).symm (j,k) 0 = j := congrArg Prod.fst he
  have hk : (finTwoArrowEquiv I).symm (j,k) 1 = k := congrArg Prod.snd he
  rw [birth, monomial, Fin.prod_univ_two, hj, hk]
  ring

omit [Nonempty I] in
include hs in
private lemma op_const (r b : ℝ) (i : I) :
    op C r (fun _ => b) i = (1+2*r)*b := by
  rw [op_apply]
  change b + r * (∑ j, ∑ k, C i j k * (b + b)) = _
  simp only [← sum_mul, hs]
  ring

omit [Nonempty I] in
include hs in
private lemma difference {r b : ℝ} (hr : 0 < r) (hb : (1+2*r)*b = 1+r)
    (V : I → I → I → ℝ) (hV : ∀ j k, op C r (V j k) = fun i => C i j k)
    (x : I → ℝ) (i : I) :
    op C r (form r b V (shifted r x)) i - op C r (shifted r x) i =
      (quad C x i - x i)/r := by
  rw [form_eq, map_add, Pi.add_apply, op_const C hs, hb, op_apply C r (shifted r x)]
  simp only [map_sum, map_smul, hV, sum_apply, Pi.smul_apply, smul_eq_mul]
  let q := shifted r x
  have hexp : (∑ j, ∑ k, r*q j*q k*C i j k) =
      r * deriv C q i + quad C x i/r - r := by
    change _ = r * (∑ j, ∑ k, C i j k * (q j + q k)) +
      (∑ j, ∑ k, C i j k * x j * x k)/r - r
    rw [show (∑ j, ∑ k, r*q j*q k*C i j k) =
      ∑ j, ∑ k, (r * (C i j k * (q j + q k)) +
        (C i j k * x j * x k)/r - r*C i j k) by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      dsimp [q, shifted]
      field_simp
      ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, hs, mul_one]
  rw [hexp]
  change 1 + r + _ - (1 + x i/r + _) = _
  rw [sub_div]
  ring

include hp hs in
private lemma form_fixed {r b : ℝ} (hr : 0 < r) (hu : r < 1/4)
    (hb : (1+2*r)*b = 1+r) (V : I → I → I → ℝ)
    (hV : ∀ j k, op C r (V j k) = fun i => C i j k) (x : I → ℝ) :
    form r b V (shifted r x) = shifted r x ↔ quad C x = x := by
  constructor
  · intro h
    funext i
    have hi := difference C hs hr hb V hV x i
    rw [h, sub_self] at hi
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hi.symm).resolve_right hr.ne')
  · intro h
    apply op_injective C hp hs hr hu
    funext i
    apply sub_eq_zero.mp
    rw [difference C hs hr hb V hV, h, sub_self, zero_div]

omit [Nonempty I] in
private def shiftEquiv {r : ℝ} (hr : 0 < r) : (I → ℝ) ≃ (I → ℝ) where
  toFun := shifted r
  invFun q i := (q i - 1) * r
  left_inv x := by
    funext i
    simp [shifted, hr.ne']
  right_inv q := by
    funext i
    simp [shifted, hr.ne']

variable [DecidableEq I]

include hp hs in
private lemma normalized {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Law I (Fin 2), Witness L ε ∧ Nonempty (Roots C ≃ L.Upper) := by
  obtain ⟨z, _, hz⟩ := exists_min_image univ
    (fun v : I × I × I => C v.1 v.2.1 v.2.2) univ_nonempty
  obtain ⟨r, hr, hr'⟩ := exists_between
    (show 0 < min (min (1/4 : ℝ) (ε/2)) (C z.1 z.2.1 z.2.2/4) from
      lt_min (lt_min (by norm_num) (by positivity)) (div_pos (hp _ _ _) (by norm_num)))
  obtain ⟨hu,hl⟩ := lt_min_iff.mp hr'
  obtain ⟨hu,he⟩ := lt_min_iff.mp hu
  obtain ⟨V, hV, hv⟩ := cols C hp hs hr hu (by
    intro i j k
    have ht : C z.1 z.2.1 z.2.2 ≤ C i j k := hz (i,j,k) (mem_univ _)
    linarith)
  let b := (1+r)/(1+2*r)
  have hb : (1+2*r)*b = 1+r := by unfold b; field_simp
  have hf := form_fixed C hp hs hr hu hb V hV
  let L : Law I (Fin 2) := {
    b := b
    p := birth r V
    bpos := by unfold b; positivity
    pos := fun i w => mul_pos hr (hv _ _ _)
    prob := fun i => by
      have h₀ : quad C 0 = 0 := by ext; simp [quad]
      simpa [form, monomial, shifted] using congrFun ((hf 0).mpr h₀) i }
  have hm : (Fintype.card (Fin 2) : ℝ) * (1-L.b) < min ε 1 := by
    have hlb : 1 - b ≤ r := by
      unfold b
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith
    rw [Fintype.card_fin, Nat.cast_ofNat]
    change 2*(1-b) < _
    exact lt_min (by linarith) (by linarith)
  refine ⟨L, ⟨by decide, hm, L.admissible (hm.trans_le (min_le_right _ _)) (by decide)⟩,
    ⟨Equiv.subtypeEquiv (shiftEquiv hr) ?_⟩⟩
  intro x
  change _ ↔ (∀ i, 1 < 1 + x i/r) ∧ form r b V (shifted r x) = shifted r x
  rw [hf]
  simp only [lt_add_iff_pos_right, div_pos_iff_of_pos_right hr]

omit [DecidableEq I] [Nonempty I] in
private def rescale (h : I → ℝ) (hh : ∀ i, 0 < h i) : (I → ℝ) ≃ (I → ℝ) where
  toFun x i := x i/h i
  invFun x i := x i*h i
  left_inv x := by funext i; exact div_mul_cancel₀ _ (hh i).ne'
  right_inv x := by funext i; exact mul_div_cancel_right₀ _ (hh i).ne'

end Lift
open Lift

/-- Normalize by any positive fixed point, then realize the whole positive
fixed set by a binary law with an arbitrarily small row mean. -/
theorem lift_binary [DecidableEq I] [Nonempty I] (C : I → I → I → ℝ)
    (hp : ∀ i j k, 0 < C i j k) (h : I → ℝ) (hh : ∀ i, 0 < h i)
    (hf : (fun i => ∑ j, ∑ k, C i j k * h j * h k) = h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Law I (Fin 2), Witness L ε ∧ Nonempty
      ({x : I → ℝ // (∀ i, 0 < x i) ∧ (fun i => ∑ j, ∑ k, C i j k * x j * x k) = x} ≃
        L.Upper) := by
  let A := fun i j k => C i j k * h j * h k / h i
  have ha : ∀ i j k, 0 < A i j k :=
    fun i j k => div_pos (mul_pos (mul_pos (hp _ _ _) (hh _)) (hh _)) (hh _)
  have hs : ∀ i, ∑ j, ∑ k, A i j k = 1 := by
    intro i
    simp only [A, ← sum_div]
    rw [show (∑ j, ∑ k, C i j k * h j * h k) = h i from congrFun hf i,
      div_self (hh i).ne']
  obtain ⟨L, hw, ⟨e⟩⟩ := normalized A ha hs hε
  refine ⟨L, hw, ⟨Equiv.trans (Equiv.subtypeEquiv (rescale h hh) ?_) e⟩⟩
  intro x
  have hx : quad A (rescale h hh x) = rescale h hh (quad C x) := by
    funext i
    change (∑ j, ∑ k, A i j k * (x j/h j) * (x k/h k)) =
      (∑ j, ∑ k, C i j k * x j * x k)/h i
    simp only [sum_div]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    have hj := hh j
    have hk := hh k
    have hi := hh i
    unfold A
    field_simp
  rw [hx, Equiv.apply_eq_iff_eq]
  exact and_congr (forall_congr' (fun i => (div_pos_iff_of_pos_right (hh i)).symm)) Iff.rfl

end «GL».Excess
