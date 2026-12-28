module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
Independent draws with arbitrary finite nonempty integer supports.
The weights outside each support are irrelevant. Scaling a list by a
positive constant permits both probabilities and unnormalised weights.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset

structure Die where
  s : Finset ℤ
  ne : s.Nonempty
  w : ℤ → ℝ
  pos : ∀ i ∈ s, 0 < w i

variable (A B : Die)

def Die.Fair (A : Die) := ∀ i ∈ A.s, ∀ j ∈ A.s, A.w i = A.w j

def fiber (n : ℤ) := (A.s ×ˢ B.s).filter fun t => t.1 + t.2 = n

@[simp] theorem mem_fiber {n i j : ℤ} :
    (i,j) ∈ fiber A B n ↔ i ∈ A.s ∧ j ∈ B.s ∧ i+j = n := by
  simp [fiber, and_assoc]

def mass (n : ℤ) := ∑ t ∈ fiber A B n, A.w t.1 * B.w t.2

def Flat := ∃ c : ℝ, ∀ i ∈ A.s, ∀ j ∈ B.s, mass A B (i+j) = c

def Question := ∀ X Y : Die, Flat X Y → X.Fair ∧ Y.Fair

def Die.base (D : Die) := D.s.min' D.ne

theorem Die.base_mem (D : Die) : D.base ∈ D.s := min'_mem _ _

theorem Die.le_label (D : Die) {i : ℤ} (hi : i ∈ D.s) : D.base ≤ i :=
  min'_le _ _ hi

def Die.x (D : Die) (i : ℤ) := D.w i / D.w D.base

theorem Die.x_pos (D : Die) {i : ℤ} (hi : i ∈ D.s) : 0 < D.x i :=
  div_pos (D.pos _ hi) (D.pos _ D.base_mem)

@[simp] theorem Die.x_base (D : Die) : D.x D.base = 1 :=
  div_self (D.pos _ D.base_mem).ne'

def UnitFlat := ∀ i ∈ A.s, ∀ j ∈ B.s,
  (∑ t ∈ fiber A B (i+j), A.x t.1 * B.x t.2) = 1

variable {A B : Die} {i j k l : ℤ}

theorem Flat.normalize (h : Flat A B) : UnitFlat A B := by
  obtain ⟨c,hc⟩ := h
  have hb : c = A.w A.base * B.w B.base := by
    rw [← hc A.base A.base_mem B.base B.base_mem]
    unfold mass
    rw [sum_eq_single (A.base,B.base)]
    · rintro ⟨a,b⟩ ht hn
      obtain ⟨ha,hb',he⟩ := (mem_fiber A B).mp ht
      have := A.le_label ha
      have := B.le_label hb'
      exact (hn (Prod.ext (by dsimp; omega) (by dsimp; omega))).elim
    · simp [A.base_mem, B.base_mem]
  intro a ha b hb'
  simp only [Die.x, div_mul_div_comm, ← sum_div]
  change mass A B (a+b) / _ = 1
  rw [hc a ha b hb', hb]
  exact div_self (mul_pos (A.pos _ A.base_mem) (B.pos _ B.base_mem)).ne'

theorem cell_pos {t : ℤ × ℤ} {n : ℤ} (ht : t ∈ fiber A B n) :
    0 < A.x t.1 * B.x t.2 := by
  obtain ⟨a,b⟩ := t
  obtain ⟨ha,hb,-⟩ := (mem_fiber A B).mp ht
  exact mul_pos (A.x_pos ha) (B.x_pos hb)

theorem UnitFlat.cell_le (h : UnitFlat A B) (hi : i ∈ A.s) (hj : j ∈ B.s) :
    A.x i * B.x j ≤ 1 := by
  rw [← h i hi j hj]
  exact single_le_sum (f := fun t : ℤ × ℤ => A.x t.1 * B.x t.2)
    (fun _ ht => (cell_pos ht).le) ((mem_fiber A B).mpr ⟨hi,hj,rfl⟩)

theorem UnitFlat.left_le (h : UnitFlat A B) (hi : i ∈ A.s) : A.x i ≤ 1 := by
  simpa using h.cell_le hi B.base_mem

theorem UnitFlat.right_le (h : UnitFlat A B) (hj : j ∈ B.s) : B.x j ≤ 1 := by
  simpa using h.cell_le A.base_mem hj

theorem UnitFlat.cross (h : UnitFlat A B) (hi : i ∈ A.s) (hj : j ∈ B.s)
    (hk : k ∈ A.s) (hl : l ∈ B.s) (hne : j ≠ l) (he : i+j=k+l) :
    A.x i * B.x j + A.x k * B.x l ≤ 1 := by
  have hs : ({(i,j),(k,l)} : Finset (ℤ × ℤ)) ⊆ fiber A B (i+j) := by
    simp [insert_subset_iff,hi,hj,hk,hl, he]
  have hsub := sum_le_sum_of_subset_of_nonneg
    (f := fun t : ℤ × ℤ => A.x t.1 * B.x t.2) hs (fun _ ht _ => (cell_pos ht).le)
  rw [h i hi j hj] at hsub
  simpa [hne] using hsub

/-- A subunit cell in a fibre of size at most two has one partner. -/
theorem UnitFlat.partner (h : UnitFlat A B) (hi : i ∈ A.s) (hj : j ∈ B.s)
    (hlt : A.x i * B.x j < 1) (hc : (fiber A B (i+j)).card ≤ 2) :
    ∃ k ∈ A.s, ∃ l ∈ B.s, j ≠ l ∧ i+j=k+l ∧ A.x i * B.x j + A.x k * B.x l = 1 := by
  have hm : (i,j) ∈ fiber A B (i+j) := (mem_fiber A B).mpr ⟨hi,hj,rfl⟩
  have he := h i hi j hj
  rw [← add_sum_erase _ _ hm] at he
  have hn : (fiber A B (i+j)).erase (i,j) ≠ ∅ := by
    intro hz
    rw [hz, sum_empty,add_zero] at he
    exact hlt.ne he
  have hone : ((fiber A B (i+j)).erase (i,j)).card = 1 := by
    have := card_pos.mpr (ne_empty_iff_nonempty.mp hn)
    rw [card_erase_of_mem hm] at this ⊢
    omega
  obtain ⟨⟨k,l⟩,hk⟩ := card_eq_one.mp hone
  have hx : (k,l) ∈ (fiber A B (i+j)).erase (i,j) := by simp [hk]
  obtain ⟨hne,hkl⟩ := mem_erase.mp hx
  obtain ⟨ha,hb,hs⟩ := (mem_fiber A B).mp hkl
  refine ⟨k,ha,l,hb,?_,hs.symm,?_⟩
  · intro h'
    exact hne (Prod.ext (by dsimp; omega) h'.symm)
  · rw [hk,sum_singleton] at he
    exact he

end Letac
