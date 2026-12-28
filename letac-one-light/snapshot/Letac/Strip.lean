module
public import Letac.Block

/-! Two selected geometric factors. The light term uses the original partner D.b,
whereas the unit terms use the partner w enlarged by all remaining factors. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

private theorem cutBinary (s : Finset ℕ) (f : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hs : ∀ k ∈ s, f k = 0 ∨ f k = 1)
    (h : (∑ k ∈ s, f k) + x ∈ ({0,1} : Set ℝ)) : x = 0 ∨ x = 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  have hn (k : ℕ) (hk : k ∈ s) : 0 ≤ f k := by
    rcases hs k hk with hh|hh <;> linarith
  have hz : ∑ k ∈ s, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    apply (hs k hk).resolve_right
    intro he
    have hle := single_le_sum hn hk
    have hxpos := lt_of_le_of_ne hx (Ne.symm h0)
    rcases (show (∑ k ∈ s, f k) + x = 0 ∨ (∑ k ∈ s, f k) + x = 1 from h) with h'|h' <;>
      linarith
  rw [hz, zero_add] at h
  exact h

theorem block.first {r : ℤ} {L : ℕ} {w : ℤ → ℝ}
    (h : 0 < L) (hn : ∀ i, 0 ≤ w i) (n : ℤ) : w n ≤ block r L w n := by
  simpa [block] using single_le_sum (f := fun k : ℕ => w (n - (k:ℤ)*r))
    (fun k _ => hn _) (mem_range.mpr h)

theorem block.two {r : ℤ} {L k : ℕ} {w : ℤ → ℝ}
    (hk : k < L) (hp : 0 < k) (hn : ∀ i, 0 ≤ w i) (n : ℤ) :
    w n + w (n - (k:ℤ)*r) ≤ block r L w n := by
  have hs : ({0,k} : Finset ℕ) ⊆ range L := by simp [insert_subset_iff]; omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => w (n - (j:ℤ)*r))
    hs (fun j _ _ => hn _)
  rw [sum_pair hp.ne, Nat.cast_zero, zero_mul, sub_zero] at h
  exact h

theorem block.diff (r : ℤ) (L : ℕ) (w : ℤ → ℝ) (n : ℤ) :
    block r L w n - block r L w (n-r) = w n - w (n-(L:ℤ)*r) := by
  induction L with
  | zero => simp [block]
  | succ L ih =>
    simp only [block, sum_range_succ] at ih ⊢
    rw [Nat.cast_succ,add_mul,one_mul,show n-((L:ℤ)*r+r) = n-r-(L:ℤ)*r by omega]
    linarith

/-- Remove a binary tail of a block from a binary total. -/
theorem cutBlock {r n : ℤ} {L k : ℕ} {w : ℤ → ℝ} {x : ℝ}
    (hk : k ≤ L) (hn : ∀ i, 0 ≤ w i) (hx : 0 ≤ x)
    (hs : ∀ j : ℕ, k ≤ j → w (n-(j:ℤ)*r) = 0 ∨ w (n-(j:ℤ)*r) = 1)
    (h : block r L w n + x ∈ ({0,1} : Set ℝ)) :
    block r k w n + x = 0 ∨ block r k w n + x = 1 := by
  have hb : 0 ≤ block r k w n := sum_nonneg (fun j _ => hn _)
  apply cutBinary (range (L-k)) (fun j => w (n-((k+j:ℕ):ℤ)*r)) _ (add_nonneg hb hx)
    (fun j _ => hs _ (by omega))
  unfold block at *
  rw [← add_assoc,add_comm _ (∑ j ∈ range k, _), ← sum_range_add, Nat.add_sub_of_le hk]
  exact h

structure Strip where
  D : One
  d : Digit
  e : Digit
  sep : separated d e
  ht : d.stride ≤ D.t
  w : ℤ → ℝ
  major : ∀ n, D.b n ≤ w n
  binary : ∀ n, n < D.t → w n = 0 ∨ w n = 1
  flat : ∀ n, block e.stride e.len (block d.stride d.len w) n + D.a * D.b (n-D.t)
    ∈ ({0,1} : Set ℝ)

namespace Strip
variable (S : Strip)

abbrev r := S.d.stride
abbrev v := S.e.stride
abbrev width := (S.d.len:ℤ)*S.r
abbrev last := S.width - S.r
def W := block S.r S.d.len S.w

theorem hr : 0 < S.r := S.d.hstride
theorem hv : S.width < S.v := S.sep
theorem hlast : S.r ≤ S.last := by
  have h := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ S.d.len by exact_mod_cast S.d.hlen) S.hr.le
  unfold last width
  omega

theorem wn (n : ℤ) : 0 ≤ S.w n := (S.D.bn n).trans (S.major n)
theorem wW (n : ℤ) : S.w n ≤ S.W n :=
  block.first (by have := S.d.hlen; omega) S.wn n
theorem Wn (n : ℤ) : 0 ≤ S.W n := (S.wn n).trans (S.wW n)
theorem bW (n : ℤ) : S.D.b n ≤ S.W n := (S.major n).trans (S.wW n)

theorem pair (n : ℤ) : S.W n + S.W (n-S.v) ≤ 1 := by
  have hp : S.W n + S.W (n-S.v) ≤ block S.v S.e.len S.W n := by
    simpa using block.two (r := S.v) (L := S.e.len) (k := 1)
      S.e.hlen (by decide) S.Wn n
  have h : block S.v S.e.len S.W n + S.D.a * S.D.b (n-S.D.t) = 0 ∨
      block S.v S.e.len S.W n + S.D.a * S.D.b (n-S.D.t) = 1 := S.flat n
  have hm := mul_nonneg S.D.ha.le (S.D.bn (n-S.D.t))
  rcases h with h|h <;> linarith

theorem bound (n : ℤ) : S.W n ≤ 1 := by linarith only [S.pair n,S.Wn (n-S.v)]

theorem next (n : ℤ) : S.w n + S.w (n-S.r) ≤ S.W n := by
  simpa [W] using block.two (r := S.r) (L := S.d.len) (k := 1) S.d.hlen (by decide) S.wn n

theorem ends (n : ℤ) : S.w n + S.w (n-S.last) ≤ S.W n := by
  have hl := S.d.hlen
  have h := block.two (r := S.r) (L := S.d.len) (k := S.d.len-1)
    (by omega) (by omega) S.wn n
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at h
  exact h

theorem diff (n : ℤ) :
    S.W n - S.W (n-S.r) = S.w n - S.w (n-S.width) :=
  block.diff _ _ _ _

theorem Wbinary {n : ℤ} (hn : n < S.D.t) : S.W n = 0 ∨ S.W n = 1 := by
  by_cases h : ∀ k ∈ range S.d.len, S.w (n-(k:ℤ)*S.r) = 0
  · exact Or.inl (sum_eq_zero h)
  push Not at h
  obtain ⟨k,hk,he⟩ := h
  have he' := (S.binary _ (show n-(k:ℤ)*S.r < S.D.t by
    have := mul_nonneg (Int.natCast_nonneg k) S.hr.le; omega)).resolve_left he
  have hle : S.w (n-(k:ℤ)*S.r) ≤ S.W n :=
    single_le_sum (f := fun k : ℕ => S.w (n-(k:ℤ)*S.r)) (fun _ _ => S.wn _) hk
  exact Or.inr (le_antisymm (S.bound _) (he' ▸ hle))

theorem early {z : ℤ} (hz : z < S.v) :
    S.W (S.D.t+z) + S.D.a*S.D.b z = 0 ∨ S.W (S.D.t+z) + S.D.a*S.D.b z = 1 := by
  have h := S.flat (S.D.t+z)
  rw [add_sub_cancel_left] at h
  have hc := cutBlock (w := S.W) (k := 1) (by have := S.e.hlen; omega) S.Wn
    (mul_nonneg S.D.ha.le (S.D.bn z)) (fun j hj => S.Wbinary (by
      have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j by omega) S.e.hstride.le
      unfold v at hz; omega)) h
  simpa [block] using hc

theorem zeroEarly {z : ℤ} (hz : z < S.v) (hb : S.D.b z = 0) :
    S.W (S.D.t+z) = 0 ∨ S.W (S.D.t+z) = 1 := by
  simpa [hb] using S.early hz

theorem low {z : ℤ} (hz : z < S.r) :
    S.w (S.D.t+z) + S.D.a*S.D.b z = 0 ∨ S.w (S.D.t+z) + S.D.a*S.D.b z = 1 := by
  have hv := S.hv
  have hr := S.hr
  have hl : S.r ≤ S.width-S.r := S.hlast
  have hc := cutBlock (w := S.w) (r := S.r) (n := S.D.t+z) (L := S.d.len) (k := 1)
    (by have := S.d.hlen; omega) S.wn (mul_nonneg S.D.ha.le (S.D.bn z))
    (fun j hj => S.binary _ (by
      have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j by omega) hr.le
      omega)) (S.early (by omega))
  simpa [block] using hc

theorem full {z : ℤ} (hz : z < 2*S.v) (h0 : S.D.b z = 0)
    (h1 : S.D.b (z-S.v) = 0) (hp : 0 < S.W (S.D.t+z)) : S.W (S.D.t+z) = 1 := by
  have h := S.flat (S.D.t+z)
  rw [add_sub_cancel_left,h0,mul_zero] at h
  have hc := cutBlock (w := S.W) (k := 2) S.e.hlen S.Wn le_rfl (fun j hj => S.Wbinary (by
    have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ j by omega) S.e.hstride.le
    unfold v at hz; omega)) h
  simp only [block, sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,zero_mul,sub_zero,
    Nat.cast_one,one_mul,add_zero] at hc
  have hb := S.zeroEarly (show z-S.v < S.v by omega) h1
  rw [← add_sub_assoc] at hb
  change S.W _ + S.W (_-S.v) = 0 ∨ S.W _ + S.W (_-S.v) = 1 at hc
  rcases hc with hc|hc <;> rcases hb with hb|hb <;> linarith

end Strip
end Letac
