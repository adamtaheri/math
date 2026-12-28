module
public import Letac.Modular
import Letac.Early
import Letac.Translated

/-! Suppose the first stride is two and the lighter position is odd.
A first odd unit below t and a first positive even partner coefficient
below 2t can be excluded together. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial
variable (D : One)

private theorem parity_lt {i j : ℕ} (hi : i ≤ D.p) (hj : j ≤ D.p) (hne : j ≠ i)
    {n : ℤ} (hpos : 0 < D.b (n-D.u i)) (hlt : n-D.u j < D.t) : D.b (n-D.u j) = 0 := by
  apply (D.binary hlt).resolve_right
  intro h
  have hle := (D.two_le n hi hj hne.symm).trans (D.mass_le n)
  linarith only [h,hpos,hle]

private theorem even_step (hr : D.r = 2) (ht : ¬ (2:ℤ) ∣ D.t)
    (hz : ∀ x : ℤ, 0 < x → x < D.t → D.b x = 0)
    (hn : ∀ x : ℤ, 0 < x → x < 2*D.t → 2 ∣ x →
       (∀ y : ℤ, 0 < y → y < x → 2 ∣ y → D.b y = 0) → D.b x ≠ 1)
    (n : ℤ) (hpos : 0 < n) (hlt : n < 2*D.t) (he : (2:ℤ) ∣ n) :
    D.b n = 0 ∧ ∀ i ≤ D.p, D.u i ≠ n-D.t := by
  suffices ∀ k : ℕ, ∀ m : ℤ, m < k → 0 < m → m < 2*D.t → (2:ℤ) ∣ m →
      D.b m = 0 ∧ ∀ i ≤ D.p, D.u i ≠ m-D.t from
    this (n.toNat+1) n (by omega) hpos hlt he
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro m hmk hm hmt hme
    have hprev (y : ℤ) (hy : 0 < y) (hym : y < m) (hp : 2 ∣ y) : D.b y = 0 :=
      (ih y (by omega) hy (by omega) hp).1
    have ht' := D.ht
    have small (j : ℕ) (hj : j ≤ D.p) (hjp : 0 < j) (hjm : D.u j < m-D.t) :
        D.b (m-D.u j) = 0 := by
      have hu := D.ub hj hjp
      have hev : 2 ∣ D.u j := by
        by_contra hodd
        exact (ih (D.t+D.u j) (by omega) (by omega) (by omega) (by omega)).2 j hj (by omega)
      exact hprev _ (by omega) (by omega) (by omega)
    have light : D.b (m-D.t) = 0 := by
      rcases lt_or_ge m D.t with h|h
      · exact D.neg _ (by omega)
      exact hz _ (by omega) (by omega)
    have off (i : ℕ) (hi : i ≤ D.p) : D.u i ≠ m-D.t := by
      intro hui
      have hi0 : i ≠ 0 := by rintro rfl; rw [D.u0] at hui; omega
      have hi1 : i ≠ 1 := by rintro rfl; rw [D.u1] at hui; omega
      have ht0 := D.translated_diag D.b0 (by omega)
      rw [add_zero] at ht0
      have hb : D.b (m-D.u i) = 1-D.a := by rw [hui,show m-(m-D.t)=D.t by omega,ht0]
      have hm0 : D.b m = 0 := by
        have hh := D.translated D.b0 (by omega) hi (Nat.pos_of_ne_zero hi0)
        rw [D.u0,hui,ite_eq_right (by omega),show D.t+0+(m-D.t)-0=m by omega] at hh
        exact hh
      have hh := D.flat m
      rw [light,mul_zero,add_zero,sum_eq_single_of_mem i (mem_range.mpr (by omega)),hb] at hh
      · rcases (show 1-D.a = 0 ∨ 1-D.a = 1 from hh) with h|h <;> linarith [D.small,D.ha]
      · intro j hj hji
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        rcases Nat.eq_zero_or_pos j with h|h
        · rwa [h,D.u0,sub_zero]
        rcases lt_or_gt_of_ne hji with h'|h'
        · have := D.sep h' hi
          exact small j hj' h (by omega)
        · have := D.sep h' hj'
          exact D.parity_lt hi hj' hji (by rw [hb]; linarith [D.small]) (by omega)
    refine ⟨?_,off⟩
    by_contra hne
    have hh := D.flat m
    rw [light,mul_zero,add_zero,sum_eq_single_of_mem 0 (by simp),D.u0,sub_zero] at hh
    · exact hn m hm hmt hme hprev ((show D.b m = 0 ∨ D.b m = 1 from hh).resolve_left hne)
    · intro j hj hj0
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rcases lt_or_gt_of_ne (off j hj') with h|h
      · exact small j hj' (Nat.pos_of_ne_zero hj0) h
      · exact D.parity_lt (Nat.zero_le _) hj' hj0
          (by rw [D.u0,sub_zero]; exact lt_of_le_of_ne (D.bn m) (Ne.symm hne)) (by omega)

theorem even_finish (hr : D.r = 2) (ht : ¬ (2:ℤ) ∣ D.t)
    (hz : ∀ x : ℤ, 0 < x → x < D.t → D.b x = 0)
    (hn : ∀ x : ℤ, 0 < x → x < 2*D.t → 2 ∣ x →
       (∀ y : ℤ, 0 < y → y < x → 2 ∣ y → D.b y = 0) → D.b x ≠ 1) :
    (∀ x : ℤ, 0 < x → x < 2*D.t → 2 ∣ x → D.b x = 0) ∧
    (∀ i ≤ D.p, 0 < i → D.b (2*D.t-D.u i) = 0) ∧
    D.b (2*D.t) = 1-D.a+D.a^2 := by
  have he := D.even_step hr ht hz hn
  have ht' := D.ht
  have ht0 := D.translated_diag D.b0 (by omega)
  rw [add_zero] at ht0
  have ha : 0 < D.a * D.b (2*D.t-D.t) := by
    rw [show 2*D.t-D.t = D.t by omega,ht0]
    exact mul_pos D.ha (sub_pos.mpr D.small)
  have hzero (i : ℕ) (hi : i ≤ D.p) (hp : 0 < i) : D.b (2*D.t-D.u i) = 0 := by
    have hu := D.ub hi hp
    rcases lt_or_gt_of_ne (D.off i hi) with h|h
    · have hev : 2 ∣ D.u i := by
        by_contra hodd
        exact (he (D.t+D.u i) (by omega) (by omega) (by omega)).2 i hi (by omega)
      exact (he _ (by omega) (by omega) (by omega)).1
    · apply (D.binary (show 2*D.t-D.u i < D.t by omega)).resolve_right
      intro hb
      have hs := single_le_sum (f := fun j => D.b (2*D.t-D.u j)) (fun _ _ => D.bn _)
        (mem_range.mpr (by omega : i < D.p+1))
      have hm := D.mass_le (2*D.t)
      unfold mass at hm
      linarith only [ha,hb,hs,hm]
  refine ⟨fun x hx hy he' => (he x hx hy he').1, hzero, ?_⟩
  have hh := D.flat (2*D.t)
  rw [sum_eq_single_of_mem 0 (by simp) (fun i hi h =>
    hzero i (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.pos_of_ne_zero h)),D.u0,sub_zero] at hh
  rcases (show D.b (2*D.t)+D.a*D.b (2*D.t-D.t) = 0 ∨ D.b (2*D.t)+D.a*D.b (2*D.t-D.t) = 1
    from hh) with h|h
  · linarith [D.bn (2*D.t)]
  rw [show 2*D.t-D.t = D.t by omega,ht0] at h
  linarith

end Letac.One
