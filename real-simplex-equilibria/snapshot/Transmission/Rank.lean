import Mathlib

/-! A three-state example concerning Bucci and Poloni, Numer. Linear Algebra Appl.
29 (2022), e2432, Remark 1 after Theorem 5.  The input directions in
`rank_failure` range over the full ambient space, hence in particular over the
tangent space. The inaccessible output direction has sum zero. -/
noncomputable section
namespace BPExample

abbrev I := Fin 3
abbrev X := I → ℝ

def active (i j k : I) : ℝ :=
  if (j.val = i.val ∧ k.val = i.val) ∨ (j.val = i.val ∧ k.val = 2) ∨ (j.val = 2 ∧ k.val = i.val)
  then 33 / 45 else 1 / 45

def R (i j k : I) : ℝ :=
  ![active 0 j k, active 1 j k, 1 - active 0 j k - active 1 j k] i

def v : X := fun _ => 1 / 3

def H (p : X × ℝ) : X :=
  fun i => p.2 * (∑ j, ∑ k, R i j k * p.1 j * p.1 k) + (1 - p.2) * v i - p.1 i

def x : X := fun i => if i.val = 2 then 1 / 2 else 1 / 4
def a : ℝ := 15 / 16
def missed : X := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0

theorem symm (i j k : I) : R i j k = R i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [R, active]

theorem strict (i j k : I) : 0 < R i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [R, active]

theorem stochastic (j k : I) : ∑ i, R i j k = 1 := by
  simp [Fin.sum_univ_three, R]

theorem sol : H (x,a) = 0 := by
  funext i
  fin_cases i <;> norm_num [show (2 : Fin 3) ≠ 0 by decide, H, Fin.sum_univ_three, R, active, x, a, v]

def gap (p : X × ℝ) := p.1 0 - p.1 1
def factor (p : X × ℝ) := 32 / 45 * p.2 * (p.1 0 + p.1 1 + 2 * p.1 2) - 1

theorem split :
    (fun p => H p 0) - (fun p => H p 1) = gap * factor := by
  funext p
  norm_num [show (2 : Fin 3) ≠ 0 by decide, H, Fin.sum_univ_three, R, active, gap, factor, v]
  ring

theorem regular : Differentiable ℝ H := by
  unfold H
  fun_prop

theorem rank_failure (d : X × ℝ) : fderiv ℝ H (x,a) d ≠ missed := by
  have hf := hasFDerivAt_pi'.mp (regular (x,a)).hasFDerivAt
  have hh := (hf 0).sub (hf 1)
  rw [split] at hh
  have hg : DifferentiableAt ℝ gap (x,a) := by unfold gap; fun_prop
  have hj : DifferentiableAt ℝ factor (x,a) := by unfold factor; fun_prop
  have he := hh.unique (hg.hasFDerivAt.mul hj.hasFDerivAt)
  have hg0 : gap (x,a) = 0 := by norm_num [gap,x]
  have hj0 : factor (x,a) = 0 := by norm_num [factor,x,a]
  rw [hg0, hj0, zero_smul, zero_smul, add_zero] at he
  have hd := DFunLike.congr_fun he d
  intro bad
  norm_num [bad, missed] at hd

theorem unique (y : X) (hn : ∀ i, 0 ≤ y i) (hy : ∑ i, y i = 1)
    (hs : H (y,a) = 0) : y = x := by
  rw [Fin.sum_univ_three] at hy
  have hz : y 2 = 1 - (y 0 + y 1) := by linarith
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  norm_num [show (2 : Fin 3) ≠ 0 by decide, H, Fin.sum_univ_three, R, active, a, v, hz] at h0 h1
  have he : y 0 = y 1 := by
    by_contra h
    have hp : (y 0 - y 1) * (2 * (y 0 + y 1) - 1) = 0 := by
      linear_combination -3 * h0 + 3 * h1
    have ht := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr h)
    have hz' : y 1 = 1 / 2 - y 0 := by linarith
    rw [hz'] at h0
    have hq : (y 0 - 1 / 4) ^ 2 = 0 := by linear_combination 3 / 2 * h0
    have hr := sq_eq_zero_iff.mp hq
    exact h (by linarith)
  rw [he] at h0
  have hp : (y 1 - 1 / 4) * (y 1 + 1 / 12) = 0 := by linear_combination -1 / 2 * h0
  have hy1 := (mul_eq_zero.mp hp).resolve_right (by linarith [hn 1])
  funext i
  fin_cases i <;> norm_num [x]
  · linarith
  · linarith
  · change y 2 = 1 / 2
    linarith

theorem example_spec :
    (∀ i j k, R i j k = R i k j) ∧
    (∀ i j k, 0 < R i j k) ∧
    (∀ j k, ∑ i, R i j k = 1) ∧
    (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧
    (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧
    1 / 2 < a ∧ a < 1 ∧ H (x,a) = 0 ∧ Differentiable ℝ H ∧
    (∑ i, missed i) = 0 ∧ (∀ d, fderiv ℝ H (x,a) d ≠ missed) ∧
    ∀ y : X, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 → H (y,a) = 0 → y = x := by
  refine ⟨symm,strict,stochastic,?_,?_,?_,?_,?_,?_,sol,regular,?_,rank_failure,unique⟩
  · intro i; norm_num [v]
  · norm_num [v, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [x]
  · norm_num [x, Fin.sum_univ_three]
  · norm_num [a]
  · norm_num [a]
  · norm_num [show (2 : Fin 3) ≠ 0 by decide, missed, Fin.sum_univ_three]

#print axioms BPExample.example_spec
end BPExample
