module
public import Letac.AP.Dual

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset Basis

variable {W : Raw}

theorem mass_mono (n : ℤ) {i : ℕ} (hi : i ≤ W.p) :
    W.b (n-W.u i)+W.a*W.b (n-W.t) ≤ mass W n :=
  add_le_add_left (single_le_sum (f := fun k => W.b (n-W.u k))
    (fun _ _ => W.bn _) (mem_range.mpr (by omega : i < W.p+1))) _

theorem mass_one (n : ℤ) (h : 0 < mass W n) : C W n = 1 := by
  simp [C,h.ne']

theorem full_unit {j : ℤ} (hj : 0 < W.b j) {i : ℕ} (hi : i ≤ W.p) : C W (j+W.u i) = 1 := by
  apply mass_one
  apply lt_of_lt_of_le _ (mass_mono _ hi)
  rw [add_sub_cancel_right]
  exact add_pos_of_pos_of_nonneg hj (mul_nonneg W.ha.le (W.bn _))

theorem meter (n : ℤ) {i k : ℕ} (hi : i ≤ W.p) (hk : k ≤ W.p) (hne : i ≠ k) :
    W.b (n-W.u i) + W.b (n-W.u k) + W.a * W.b (n-W.t) ≤ 1 := by
  have hs : ({i,k} : Finset ℕ) ⊆ range (W.p+1) := by
    simp [insert_subset_iff];omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j => W.b (n-W.u j)) hs
    (fun _ _ _ => W.bn _)
  rw [sum_pair hne] at h
  have he := mbin W n
  unfold mass at he
  rcases he with he|he <;> linarith

theorem pos1 (W : Raw) : 1 ≤ W.p := by have := W.hp;omega
theorem hr (W : Raw) : 0 < W.u 1 := by simpa [W.u0] using W.inc (by decide : 0 < 1) (pos1 W)

theorem early (W : Raw) {n : ℤ} (h : n < W.t) : W.b n = 0 ∨ W.b n = 1 := by
  have hn := below W 1 n (by simpa)
  obtain ⟨f,hf⟩ := hn
  simp at hf
  have hz := W.bn n
  have ho := W.bound n
  rw [hf] at hz ho ⊢
  have h₁ : 0 ≤ f 0 := by exact_mod_cast hz
  have h₂ : f 0 ≤ 1 := by exact_mod_cast ho
  exact_mod_cast (show f 0 = 0 ∨ f 0 = 1 by omega)

theorem origin (W : Raw) {i : ℕ} (hi : i ≤ W.p) (h : 0 < i) :
    W.b (W.u i) = 0 ∧ W.b (W.u i-W.t) = 0 := by
  have he := meter (W.u i) hi (Nat.zero_le _) h.ne'
  rw [sub_self,W.b0,W.u0,sub_zero] at he
  have h₁ := W.bn (W.u i)
  have h₂ := W.bn (W.u i-W.t)
  have hp := mul_nonneg W.ha.le h₂
  exact ⟨by linarith,(mul_eq_zero.mp (show W.a*W.b (W.u i-W.t)=0 by linarith)).resolve_left W.ha.ne'⟩

theorem first (W : Raw) : W.b W.t = 1-W.a ∧ W.b (W.t-W.u 1) = 0 := by
  have ht := mass_mono W.t (Nat.zero_le W.p)
  have hh : 0 < mass W W.t :=
    (show 0 < W.b (W.t-W.u 0)+W.a*W.b (W.t-W.t) by
      rw [sub_self,W.b0,mul_one]; exact add_pos_of_nonneg_of_pos (W.bn _) W.ha).trans_le ht
  have hm := (mbin W W.t).resolve_left hh.ne'
  have hz (i : ℕ) (hi : i ≤ W.p) (hp : 0 < i) : W.b (W.t-W.u i) = 0 := by
    have hpos := W.inc hp hi
    rw [W.u0] at hpos
    apply (early W (by omega : W.t-W.u i < W.t)).resolve_right
    intro he
    have hl := mass_mono W.t hi
    rw [sub_self,W.b0,mul_one,hm,he] at hl
    linarith [W.ha]
  rw [mass,sum_eq_single_of_mem 0 (by simp) (fun i hi h => hz i
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.pos_of_ne_zero h)),W.u0,sub_zero,
    sub_self,W.b0,mul_one] at hm
  exact ⟨by linarith,hz _ (pos1 W) (by decide)⟩

theorem below_gap (W : Raw) {n : ℤ} (hn : n < W.u 1) :
    mass W n = W.b n + W.a*W.b (n-W.t) := by
  rw [mass,sum_eq_single_of_mem 0 (by simp),W.u0,sub_zero]
  intro i hi hne
  have hip := Nat.le_of_lt_succ (mem_range.mp hi)
  have hi1 : W.u 1 ≤ W.u i := by
    rcases (show 1 ≤ i by omega).eq_or_lt with h|h
    · rw [h]
    · exact (W.inc h hip).le
  exact W.neg _ (by omega)

theorem vanish (W : Raw) (i : ℕ) (hi : 0 < i) : C W (W.u 1-i*W.t) = 0 := by
  suffices ∀ j : ℕ, W.b (W.u 1-↑(j+1)*W.t) = 0 ∧ C W (W.u 1-↑(j+1)*W.t) = 0 by
    cases i with
    | zero => omega
    | succ j => exact (this j).2
  have h (n : ℤ) (hn : n < W.u 1) (hz : W.b n = 0) :
      C W n = 0 ∧ W.b (n-W.t) = 0 := by
    have hm := below_gap W hn
    rw [hz,zero_add] at hm
    have hle := mul_le_mul_of_nonneg_left (W.bound (n-W.t)) W.ha.le
    have hm0 := (mbin W n).resolve_right (by linarith [W.small])
    exact ⟨by simp [C,hm0],(mul_eq_zero.mp (hm.symm.trans hm0)).resolve_left W.ha.ne'⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,one_mul]
    have hh := (origin W (pos1 W) (by decide)).2
    exact ⟨hh,(h _ (by have := W.ht;omega) hh).1⟩
  | succ j ih =>
    have := W.ht
    have hh := (h _ (by have : 0 < (↑(j+1):ℤ)*W.t := (by positivity);omega) ih.1).2
    rw [show W.u 1-↑(j+1)*W.t-W.t=W.u 1-↑(j+1+1)*W.t by push_cast;ring] at hh
    exact ⟨hh,(h _ (by have : 0 < (↑(j+1+1):ℤ)*W.t := (by positivity);omega) hh).1⟩

theorem different (B : Basis W.a) (c : ℤ) (hc : c = 0 ∨ c = 1) :
    ∃ i, 0 < i ∧ i < B.d ∧ B.e i ≠ c := by
  by_contra! h
  have ha := W.ha
  have hs := W.small
  have q (i : ℕ) (hi : i < B.d) :
      |B.q i| ≤ 1 ∧ B.q i ≠ 0 ∧ (c = 1 → 0 < B.q i) := by
    induction i with
    | zero => simp [B.q0]
    | succ i ih =>
      obtain ⟨hl,hn,hp⟩ := ih (by omega)
      rw [B.step i (by omega), h _ (by omega) hi]
      rcases hc with rfl|rfl
      · simp only [Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos ha]
        refine ⟨(mul_le_mul_of_nonneg_left hl ha.le).trans (by linarith),
          neg_ne_zero.mpr (mul_ne_zero ha.ne' hn),by omega⟩
      · have hz := hp rfl
        rw [abs_of_pos hz] at hl
        have hh := mul_pos ha hz
        have ho := mul_le_mul_of_nonneg_left hl ha.le
        rw [Int.cast_one,abs_of_pos (by linarith)]
        exact ⟨by linarith,by linarith,by intros;linarith⟩
  have hd := B.hd
  obtain ⟨hl,hn,_⟩ := q (B.d-1) (by omega)
  have he := B.step (B.d-1) (by omega)
  rw [Nat.sub_add_cancel hd,B.qd] at he
  have hg : (B.e B.d:ℝ) = W.a*B.q (B.d-1) := by linarith
  have hh : |(B.e B.d:ℝ)| < 1 := by
    rw [hg,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hl ha.le).trans_lt (by linarith)
  have hi : |B.e B.d| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hi
  rw [show B.e B.d = 0 by omega,Int.cast_zero] at hg
  exact mul_ne_zero ha.ne' hn hg.symm

theorem deg (B : Basis W.a) : 2 ≤ B.d := by
  obtain ⟨i,hi,hd,-⟩ := different B 0 (.inl rfl)
  omega

theorem tpos (W : Raw) : 0 < W.b W.t := by rw [(first W).1];exact sub_pos.mpr W.small

end Letac.AP
