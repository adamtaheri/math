module
public import Letac.Strip

/-! Two distinguished progressions when the light label precedes the
first positive unit. The residual partner G contains the middle digits. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

structure Short where
  r : ℤ
  t : ℤ
  v : ℤ
  Q : ℕ
  a : ℝ
  b : ℤ → ℝ
  G : ℤ → ℝ
  ht : 0 < t
  hr : t < r
  hv : 2*r < v
  hQ : 2 ≤ Q
  ha : 0 < a
  half : a < 1/2
  third : a*3 ≠ 1
  bn : ∀ n, 0 ≤ b n
  neg : ∀ n, n < 0 → b n = 0
  b0 : b 0 = 1
  early : ∀ n, n < t → b n = 0 ∨ b n = 1
  major : ∀ n, b n ≤ G n
  same : ∀ n, n ≤ 2*r → G n = b n
  peel : ∀ n, n ≤ t+2*r → G n < 1 → G n = b n
  flat : ∀ n, block v Q (fun z => G z + G (z-r)) n + a*b (n-t) ∈ ({0,1}:Set ℝ)

namespace Short
variable (S : Short)
def V (n : ℤ) := S.G n + S.G (n-S.r)
def C (n : ℤ) := block S.v S.Q S.V n + S.a*S.b (n-S.t)

theorem Gn (n : ℤ) : 0 ≤ S.G n := (S.bn _).trans (S.major n)
theorem GV (n : ℤ) : S.G n ≤ S.V n := le_add_of_nonneg_right (S.Gn _)
theorem bV (n : ℤ) : S.b n ≤ S.V n := (S.major _).trans (S.GV n)
theorem Vn (n : ℤ) : 0 ≤ S.V n := (S.Gn _).trans (S.GV n)
theorem cbin (n : ℤ) : S.C n = 0 ∨ S.C n = 1 := S.flat n

theorem side (n : ℤ) : S.V n + S.V (n-S.v) ≤ S.C n := by
  have h := block.two (r:=S.v) (L:=S.Q) (k:=1) S.hQ (by decide) S.Vn n
  rw [Nat.cast_one,one_mul] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg S.ha.le (S.bn _)))

theorem pair (n : ℤ) : S.V n + S.V (n-S.v) ≤ 1 := by
  apply (S.side n).trans
  rcases S.cbin n with h|h <;> linarith only [h]

theorem bound (n : ℤ) : S.V n ≤ 1 := by linarith only [S.pair n,S.Vn (n-S.v)]

theorem bb (n : ℤ) : S.b n ≤ 1 := (S.bV n).trans (S.bound _)

theorem below (n : ℤ) (hn : n < S.v) :
    S.V n + S.a*S.b (n-S.t)=0 ∨ S.V n + S.a*S.b (n-S.t)=1 := by
  have hv := S.hv
  have ht := S.ht
  have hr := S.hr
  have hb : block S.v S.Q S.V n = S.V n := by
    rw [block,sum_eq_single_of_mem 0 (mem_range.mpr (by have := S.hQ; omega))]
    · simp
    intro k _ hk
    have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) (show 0 ≤ S.v by omega)
    rw [V,S.same _ (by omega),S.same _ (by omega),S.neg _ (by omega),S.neg _ (by omega),add_zero]
  simpa only [C,hb] using S.cbin n

theorem up {n : ℤ} (h : 0 < S.V n) :
    S.a*(S.b (n-S.t)-S.b (n+S.v-S.t)) ≤ S.V (n+S.v) := by
  have h1 := S.side (n+S.v)
  rw [add_sub_cancel_right] at h1
  have hc : S.C (n+S.v) = 1 := (S.cbin _).resolve_left (by
    linarith only [h1,h,S.Vn (n+S.v)])
  have hc0 : S.C n = 1 := (S.cbin _).resolve_left (by
    linarith only [S.side n,h,S.Vn (n-S.v)])
  have hd := block.diff S.v S.Q S.V (n+S.v)
  rw [add_sub_cancel_right] at hd
  unfold C at hc hc0
  linarith only [hd,hc,hc0,S.Vn (n+S.v-(S.Q:ℤ)*S.v)]

end Short
end Letac
