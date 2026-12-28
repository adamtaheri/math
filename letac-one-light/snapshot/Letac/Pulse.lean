module
public import Letac.Strip

/-! Consecutive binary window sums after an isolated fractional entry. -/
@[expose] public section
noncomputable section
namespace Letac

private theorem pulseTail {d : ℤ} {L : ℕ} {f : ℤ → ℝ} {a : ℝ}
    (hL : 3 ≤ L) (ha : 0 < a) (hs : a < 1) (hn : ∀ i, 0 ≤ f i)
    (h0 : f 0 = 1-a) (hstart : block d L f 0 = 1-a)
    {k : ℕ} (hk : 0 < k)
    (hbin : ∀ j : ℕ, 0 < j → j < k →
      block d L f ((j:ℤ)*d) = 0 ∨ block d L f ((j:ℤ)*d) = 1) :
    block d L f ((k:ℤ)*d) - f ((k:ℤ)*d) =
      if k % L = 0 then a else if k % L = 1 then 1-a else 1 := by
  have hz (j : ℕ) (hj : 0 < j) (hjL : j < L) : f (0-(j:ℤ)*d) = 0 := by
    have hh := block.two (r := d) hjL hj hn 0
    linarith only [hh, hn (0-(j:ℤ)*d), h0, hstart]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := block.diff d L f ((k:ℤ)*d)
    have hp (j : ℕ) (hj : 0 < j) (hl : j < k) :
        block d L f ((j:ℤ)*d) = 1 ∧
        1 - f ((j:ℤ)*d) =
          if j % L = 0 then a else if j % L = 1 then 1-a else 1 := by
      have hh := ih j hl hj (fun i hi hij => hbin i hi (lt_trans hij hl))
      have hpos : 0 < block d L f ((j:ℤ)*d) := by
        have := hn ((j:ℤ)*d)
        split_ifs at hh <;> linarith
      have hone := (hbin j hj hl).resolve_left (ne_of_gt hpos)
      exact ⟨hone, hone ▸ hh⟩
    by_cases hkL : k < L
    · rw [Nat.mod_eq_of_lt hkL, ite_eq_right hk.ne']
      have hzero := hz (L-k) (by omega) (by omega)
      rw [Nat.cast_sub hkL.le, sub_mul, show 0 - ((L:ℤ)*d - (k:ℤ)*d) =
        (k:ℤ)*d - (L:ℤ)*d by omega] at hzero
      by_cases hk1 : k = 1
      · subst k
        simp only [Nat.cast_one, one_mul, sub_self, ite_true] at he hzero ⊢
        linarith only [he,hzero,hstart]
      · rw [ite_eq_right hk1]
        have hprev := (hp (k-1) (by omega) (by omega)).1
        rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at hprev
        linarith only [he,hprev,hzero]
    · have hprev := (hp (k-1) (by omega) (by omega)).1
      rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at hprev
      by_cases hke : k = L
      · subst k
        rw [Nat.mod_self, ite_eq_left rfl]
        rw [sub_self] at he
        linarith only [he,hprev,h0]
      · have hlag := (hp (k-L) (by omega) (by omega)).2
        rw [Nat.cast_sub (by omega),sub_mul] at hlag
        rw [Nat.mod_eq_sub_mod (show k ≥ L by omega)]
        linarith only [he,hprev,hlag]

/-- Across an uninterrupted binary run the pulse repeats every L steps.
The second alternative identifies the location of the surviving weight. -/
theorem pulse {d : ℤ} {L : ℕ} {f : ℤ → ℝ} {a : ℝ}
    (hd : 0 < d) (hL : 3 ≤ L) (ha : 0 < a) (hs : a < 1) (hn : ∀ i, 0 ≤ f i)
    (h0 : f 0 = 1-a) (hstart : block d L f 0 = 1-a)
    {k : ℕ} (hk : 0 < k)
    (hbin : ∀ j : ℕ, 0 < j → j < k →
      block d L f ((j:ℤ)*d) = 0 ∨ block d L f ((j:ℤ)*d) = 1) :
    let x := (k:ℤ)*d
    let tail := block d L f x - f x
    tail = a ∨ (tail = 1-a ∧ 0 < f (x-d)) ∨ tail = 1 := by
  dsimp only
  have he := pulseTail hL ha hs hn h0 hstart hk hbin
  rw [he]
  split_ifs with hm hm
  · exact .inl rfl
  · right; left
    refine ⟨rfl, ?_⟩
    by_cases hsmall : (k:ℤ)*d ≤ d
    · have hk1 : k = 1 := by
        by_contra hne
        have := mul_lt_mul_of_pos_right (show (1:ℤ) < k by omega) hd
        rw [one_mul] at this
        exact (not_lt.mpr hsmall) this
      subst k
      simp only [Nat.cast_one,one_mul,sub_self,h0]
      linarith
    have hk1 : k ≠ 1 := by
      intro h
      simp [h] at hsmall
    have hmod : (k-1) % L = 0 := by
      have hlt := Nat.mod_lt (k-1) (show 0 < L by omega)
      have hh : ((k-1) % L + 1) % L = 1 := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel hk, hm]
      by_cases h : (k-1) % L + 1 = L
      · rw [h,Nat.mod_self] at hh
        omega
      rw [Nat.mod_eq_of_lt (by omega : (k-1) % L + 1 < L)] at hh
      omega
    have hprev := pulseTail hL ha hs hn h0 hstart (show 0 < k-1 by omega)
      (fun j hj hjk => hbin j hj (by omega))
    rw [ite_eq_left hmod,Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at hprev
    have hprevbin := hbin (k-1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at hprevbin
    rcases hprevbin with hb|hb <;> linarith [hn ((k:ℤ)*d-d)]
  · exact .inr (.inr rfl)

end Letac
