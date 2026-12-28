import Frontier.Inverse

/-! # Extinction conditioning on finite tree histories

A cylinder specifies every offspring word up to a given depth. Summing over
its extensions to a later generation gives the joint probability of the
cylinder and extinction by then. The Bayes ratios converge to the original
cylinder masses. Everything here takes place on finite sample spaces.
-/
noncomputable section
namespace «GL».Law
open Finset Filter Topology
open scoped Classical

/-- The type of the ancestor is supplied separately. At depth zero the ancestor
is still alive. At positive depth, `none` is death and `some (w,t)` records the
types of the children and each child's history in its own slot. -/
def History (I J : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Option ((J → I) × (J → History I J n))

namespace History
variable {I J : Type}

instance instFintype [Fintype I] [DecidableEq I] [Fintype J] :
    (n : ℕ) → Fintype (History I J n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (History I J n) := instFintype n
    inferInstanceAs (Fintype (Option ((J → I) × (J → History I J n))))

/-- At least one individual is alive at the terminal generation. -/
def survives : (n : ℕ) → History I J n → Prop
  | 0, _ => True
  | _ + 1, none => False
  | n + 1, some (_, t) => ∃ j, survives n (t j)

/-- Discard the last `r` generations of a longer observation. -/
def restrict (r : ℕ) : (n : ℕ) → History I J (r + n) → History I J n
  | 0, _ => ()
  | _ + 1, none => none
  | n + 1, some (w, t) => some (w, fun j => restrict r n (t j))

theorem survives_restrict (r n : ℕ) (t : History I J (r + n)) :
    survives (r + n) t → survives n (restrict r n t) := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    change Option ((J → I) × (J → History I J (r + n))) at t
    rcases t with _ | ⟨w, t⟩
    · exact False.elim
    · rintro ⟨j, hj⟩
      exact ⟨j, ih (t j) hj⟩

variable [Fintype J] (δ : I → ℝ) (p : I → (J → I) → ℝ)

/-- Multiply the independent reproduction probabilities, with an additional
factor `x k` for each terminal individual of type `k`. -/
def weight (x : I → ℝ) : (n : ℕ) → I → History I J n → ℝ
  | 0, i, _ => x i
  | _ + 1, i, none => δ i
  | n + 1, i, some (w, t) => p i w * ∏ j, weight x n (w j) (t j)

/-- Probability of an individual depth-`n` cylinder rooted at type `i`. -/
def mass (n : ℕ) (i : I) := weight δ p 1 n i

theorem mass_pos (hd : ∀ i, 0 < δ i) (hp : ∀ i w, 0 < p i w)
    (n : ℕ) (i : I) (t : History I J n) : 0 < mass δ p n i t := by
  unfold mass
  induction n generalizing i with
  | zero => exact zero_lt_one
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at t
    rcases t with _ | ⟨w, t⟩
    · exact hd i
    · exact mul_pos (hp i w) (prod_pos fun j _ => ih (w j) (t j))

theorem weight_zero (n : ℕ) (i : I) (t : History I J n) :
    weight δ p 0 n i t = if ¬survives n t then mass δ p n i t else 0 := by
  unfold mass
  induction n generalizing i with
  | zero => simp [survives, weight]
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at t
    rcases t with _ | ⟨w, t⟩
    · simp [survives, weight]
    · simp only [survives, weight, ih, prod_ite_zero, mem_univ, forall_const,
        not_exists, mul_ite, mul_zero]

theorem continuous_weight (n : ℕ) (i : I) (t : History I J n) :
    Continuous fun x => weight δ p x n i t := by
  induction n generalizing i with
  | zero => exact continuous_apply i
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at t
    rcases t with _ | ⟨w, t⟩
    · exact continuous_const
    · simp only [weight]
      exact continuous_const.mul (continuous_finset_prod univ fun j _ => ih (w j) (t j))

variable [Fintype I] [DecidableEq I]

theorem sum_weight (x : I → ℝ) (n : ℕ) (i : I) :
    ∑ t, weight δ p x n i t = (offspringPGF δ p)^[n] x i := by
  induction n generalizing i with
  | zero => exact Fintype.sum_unique (ι := Unit) _
  | succ n ih =>
    rw [Function.iterate_succ_apply', offspringPGF]
    change (∑ t : Option ((J → I) × (J → History I J n)), weight δ p x (n + 1) i t) = _
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [weight, monomial]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, ← Fintype.prod_sum]
    simp_rw [ih]

omit [DecidableEq I] in
private theorem pgf_one (h : ∀ i, δ i + ∑ w, p i w = 1) :
    offspringPGF δ p 1 = 1 := by
  funext i
  simpa [offspringPGF, monomial] using h i

theorem total (h : ∀ i, δ i + ∑ w, p i w = 1) (n : ℕ) (i : I) :
    ∑ t, mass δ p n i t = 1 := by
  unfold mass
  rw [sum_weight, Function.iterate_fixed (pgf_one δ p h)]
  rfl

/-- Probability that generation `n` is empty. -/
def extinctBy (n : ℕ) (i : I) : ℝ :=
  ∑ t with ¬survives n t, mass δ p n i t

theorem extinctBy_eq (n : ℕ) (i : I) :
    extinctBy δ p n i = (offspringPGF δ p)^[n] 0 i := by
  unfold extinctBy
  rw [← sum_weight, sum_filter]
  exact sum_congr rfl fun t _ => (weight_zero δ p n i t).symm

/-- Sum over all completions of a prefix. Each individual alive at the
cut contributes an independent `r`-generation generating function. -/
theorem sum_extensions (x : I → ℝ) (r n : ℕ) (i : I) (u : History I J n) :
    (∑ t with restrict r n t = u, weight δ p x (r + n) i t) =
      weight δ p ((offspringPGF δ p)^[r] x) n i u := by
  induction n generalizing i with
  | zero =>
    change Unit at u
    cases u
    simp [restrict, weight, sum_weight]
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at u
    rw [sum_filter]
    change (∑ t : Option ((J → I) × (J → History I J (r + n))),
      if restrict r (n + 1) t = u then weight δ p x (r + n + 1) i t else 0) = _
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    rcases u with _ | ⟨w, u⟩
    · simp [restrict, weight]
    · have he (w' : J → I) (t : J → History I J n) :
          (some (w', t) : History I J (n + 1)) = some (w, u) ↔ w' = w ∧ ∀ j, t j = u j := by
        change some (w', t) = some (w, u) ↔ _
        rw [Option.some.injEq, Prod.mk.injEq, ← funext_iff]
      simp only [restrict, weight, reduceCtorEq, if_false, zero_add, he, ite_and]
      rw [sum_eq_single w]
      · simp only [↓reduceIte]
        simp_rw [← ih, sum_filter]
        rw [Fintype.prod_sum, mul_sum]
        simp only [prod_ite_zero, mem_univ, forall_const, mul_ite, mul_zero]
      · intro w' _ h
        simp [h]
      · simp

/-- Consistency of the finite-dimensional distributions. -/
theorem restrict_mass (h : ∀ i, δ i + ∑ w, p i w = 1)
    (r n : ℕ) (i : I) (u : History I J n) :
    (∑ t with restrict r n t = u, mass δ p (r + n) i t) = mass δ p n i u := by
  unfold mass
  rw [sum_extensions, Function.iterate_fixed (pgf_one δ p h)]

/-- The joint probability is a sum of actual masses at the later depth. -/
def joint (r n : ℕ) (i : I) (u : History I J n) : ℝ :=
  ∑ t with restrict r n t = u ∧ ¬survives (r + n) t, mass δ p (r + n) i t

theorem joint_eq (r n : ℕ) (i : I) (u : History I J n) :
    joint δ p r n i u = weight δ p ((offspringPGF δ p)^[r] 0) n i u := by
  unfold joint
  rw [← sum_extensions]
  simp only [sum_filter, weight_zero, ite_and]

/-- Grouping a joint event according to the depth-`n` history. -/
theorem sum_joint (r n : ℕ) (i : I) (E : History I J n → Prop) [DecidablePred E] :
    (∑ u with E u, joint δ p r n i u) =
      ∑ t with E (restrict r n t) ∧ ¬survives (r + n) t, mass δ p (r + n) i t := by
  simp_rw [joint, sum_filter (fun t => restrict r n t = _ ∧ ¬survives (r + n) t), ite_and]
  rw [sum_comm, sum_filter (fun t => E (restrict r n t) ∧ ¬survives (r + n) t)]
  simp only [sum_ite_eq, mem_filter, mem_univ, true_and, ite_and]

/-- Population vectors from the ancestor through generation `n`, inclusive. -/
def path : (n : ℕ) → I → History I J n → Fin (n + 1) → I → ℕ
  | 0, i, _ => fun _ k => if i = k then 1 else 0
  | _ + 1, i, none => Fin.cases (fun k => if i = k then 1 else 0) (fun _ _ => 0)
  | n + 1, i, some (w, t) => Fin.cases (fun k => if i = k then 1 else 0)
      (fun s k => ∑ j, path n (w j) (t j) s k)

omit [Fintype I] in
theorem survives_iff (n : ℕ) (i : I) (t : History I J n) :
    survives n t ↔ ∃ k, 0 < path n i t (Fin.last n) k := by
  induction n generalizing i with
  | zero => exact ⟨fun _ => ⟨i, by simp [path]⟩, fun _ => trivial⟩
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at t
    rw [← Fin.succ_last]
    rcases t with _ | ⟨w, t⟩
    · simp only [survives, path, Fin.cases_succ]
      simp
    · simp only [survives, path, Fin.cases_succ, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
        mem_univ, true_and]
      rw [exists_comm (α := I)]
      exact exists_congr fun j => ih (w j) (t j)

/-- The terminal weight depends on the tree only through its final counts. -/
theorem weight_path (x : I → ℝ) (n : ℕ) (i : I) (t : History I J n) :
    weight δ p x n i t = mass δ p n i t * ∏ k, x k ^ path n i t (Fin.last n) k := by
  unfold mass
  induction n generalizing i with
  | zero => simp [weight, path]
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at t
    rw [← Fin.succ_last]
    rcases t with _ | ⟨w, t⟩
    · simp only [weight, path, Fin.cases_succ, pow_zero, prod_const_one, mul_one]
    · simp only [weight, ih, prod_mul_distrib, path, Fin.cases_succ, ← prod_pow_eq_pow_sum]
      rw [mul_assoc, Finset.prod_comm]

/-- The first population after the ancestor has the count law used in
`Law.inverseEquiv`. -/
theorem generation_one (i : I) (z : I → ℕ) :
    (∑ t with path 1 i t (Fin.last 1) = z, mass δ p 1 i t) = countMass δ p i z := by
  rw [sum_filter]
  change (∑ t : Option ((J → I) × (J → History I J 0)),
    if path 1 i t (Fin.last 1) = z then mass δ p 1 i t else 0) = _
  rw [Fintype.sum_option, Fintype.sum_prod_type, ← Fin.succ_last]
  haveI : Unique (History I J 0) := inferInstanceAs (Unique Unit)
  simp only [mass, weight, path, Fin.cases_succ, Fintype.sum_unique, Pi.one_apply, prod_const_one,
    mul_one, countMass, sum_filter, eq_comm (a := z) (b := 0)]
  rfl

/-- Probability of a prescribed finite path of population counts. -/
def pathMass (n : ℕ) (i : I) (z : Fin (n + 1) → I → ℕ) : ℝ :=
  ∑ u with path n i u = z, mass δ p n i u

/-- Probability of the prescribed path and extinction by generation `r+n`. -/
def pathJoint (r n : ℕ) (i : I) (z : Fin (n + 1) → I → ℕ) : ℝ :=
  ∑ t with path n i (restrict r n t) = z ∧ ¬survives (r + n) t, mass δ p (r + n) i t

end History

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {L : Law I J} {δ a : I → ℝ} {p : I → (J → I) → ℝ}

namespace Conjugate
open History
variable (H : L.Conjugate δ p a)
include H

/-- The factors for all internal individuals cancel, leaving only the
extinction probability of the ancestor. -/
theorem weight_extinction (n : ℕ) (i : I) (u : History I J n) :
    weight δ p a n i u = mass (fun _ => L.b) L.p n i u * a i := by
  unfold mass
  induction n generalizing i with
  | zero => simp [weight]
  | succ n ih =>
    change Option ((J → I) × (J → History I J n)) at u
    rcases u with _ | ⟨w, t⟩
    · exact (div_eq_iff (H.interior i).1.ne').mp (H.condition_death i)
    · have hw := (div_eq_iff (H.interior i).1.ne').mp (H.condition_word i w)
      unfold monomial at hw
      simp only [weight, ih, prod_mul_distrib]
      rw [mul_left_comm, hw]
      ring

theorem joint_limit (n : ℕ) (i : I) (u : History I J n) :
    Tendsto (fun r => joint δ p r n i u) atTop
      (𝓝 (mass (fun _ => L.b) L.p n i u * a i)) := by
  rw [← H.weight_extinction]
  simp_rw [joint_eq]
  exact ((continuous_weight δ p n i u).tendsto a).comp H.extinction

end Conjugate

end «GL».Law
