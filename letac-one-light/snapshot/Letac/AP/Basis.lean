module
public import Letac.AP.Power

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset
variable (W : Raw)

def mass (n : ℤ) := (∑ i ∈ range (W.p+1), W.b (n-W.u i)) + W.a * W.b (n-W.t)

theorem mbin (n : ℤ) : mass W n = 0 ∨ mass W n = 1 := W.flat n

theorem rem (n : ℤ) :
    W.b n - (-W.a)*W.b (n-W.t) =
      mass W n - ∑ i ∈ (range (W.p+1)).erase 0, W.b (n-W.u i) := by
  unfold mass
  rw [← add_sum_erase _ (fun i => W.b (n-W.u i)) (show 0 ∈ range (W.p+1) by simp),
    W.u0,sub_zero]
  ring

theorem below (n : ℕ) (j : ℤ) (h : j < ↑n*W.t) : P (-W.a) n (W.b j) := by
  induction n generalizing j with
  | zero =>
    simp at h
    rw [W.neg _ h]; exact P.zero
  | succ n ih =>
    suffices ∀ N : ℕ, ∀ k : ℤ, k < N → k < ↑(n+1)*W.t → P (-W.a) (n+1) (W.b k) from
      this (j.toNat+1) j (by omega) h
    intro N
    induction N with
    | zero =>
      intro k hk _
      rw [W.neg _ (by omega)]; exact P.zero
    | succ N ip =>
      intro k hk hl
      have hm : P (-W.a) (n+1) (mass W k) := by
        rcases mbin W k with e|e
        · rw [e];exact P.zero
        · rw [e];exact P.one (by omega)
      have he := rem W k
      rw [sub_eq_iff_eq_add.mp he]
      apply P.add (hm.sub (P.sum ?_))
      · exact (ih _ (by push_cast at hl;rw [add_mul,one_mul] at hl;omega)).next
      · intro i hi
        obtain ⟨hi0,hi⟩ := mem_erase.mp hi
        have hh := W.inc (Nat.pos_of_ne_zero hi0) (Nat.le_of_lt_succ (mem_range.mp hi))
        rw [W.u0] at hh
        exact ip _ (by omega) (by omega)

private theorem leading (n : ℕ) : P (-W.a) n (W.b (n*W.t)-(-W.a)^n) := by
  induction n with
  | zero => simpa [W.b0] using (P.zero (a:=-W.a) (n:=0))
  | succ n ih =>
    let k : ℤ := ↑(n+1)*W.t
    have hm : P (-W.a) (n+1) (mass W k) := by
      rcases mbin W k with e|e
      · rw [e];exact P.zero
      · rw [e];exact P.one (by omega)
    have hh : P (-W.a) (n+1) (W.b k-(-W.a)*W.b (k-W.t)) := by
      rw [rem]
      apply hm.sub
      apply P.sum
      intro i hi
      obtain ⟨hi0,hi⟩ := mem_erase.mp hi
      have hh := W.inc (Nat.pos_of_ne_zero hi0) (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [W.u0] at hh
      exact below W _ _ (by unfold k; omega)
    rw [show k-W.t = n*W.t by unfold k;push_cast;ring] at hh
    convert hh.add ih.next using 1
    unfold k
    rw [pow_succ']
    ring

theorem monic : ∃ n, P (-W.a) n ((-W.a)^n) := by
  obtain ⟨N,hN⟩ := W.finite
  let n := N.toNat+1
  have h : N < n*W.t := by
    have := W.ht
    have hz : N < (n:ℤ) := by unfold n;omega
    exact hz.trans_le (by nlinarith)
  have hh := leading W n
  rw [hN _ h,zero_sub] at hh
  exact ⟨n,by simpa using hh.mul (-1)⟩

structure Basis (a : ℝ) where
  d : ℕ
  hd : 0 < d
  q : ℕ → ℝ
  e : ℕ → ℤ
  e0 : e 0 = 1
  q0 : q 0 = 1
  qd : q d = 0
  step : ∀ i < d, q (i+1) = e (i+1) - a*q i
  independent (f : ℕ → ℤ) (hf : ∑ i ∈ range d, f i * q i = (0:ℝ)) :
    ∀ i < d, f i = 0

theorem basis : Nonempty (Basis W.a) := by
  obtain ⟨n,hn⟩ := monic W
  obtain ⟨d,hd,⟨f,hf⟩,hmin⟩ := P.minimal hn
  let q (n : ℕ) := (-W.a)^n - ∑ i ∈ range n, f (d-n+i)*(-W.a)^i
  let e (n : ℕ) := if n = 0 then 1 else -f (d-n)
  have hlow (i : ℕ) : P (-W.a) i ((-W.a)^i - q i) := by
    unfold q
    rw [sub_sub_cancel]
    exact ⟨fun j => f (d-i+j),rfl⟩
  refine ⟨d,hd,q,e,by simp [e],by simp [q],by simp [q,hf],?_,?_⟩
  · intro i hi
    unfold q e
    rw [sum_range_succ']
    have hs :
        (∑ j ∈ range i, f (d-(i+1)+(j+1))*(-W.a)^(j+1)) =
          (-W.a)*(∑ j ∈ range i, f (d-i+j)*(-W.a)^j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show d-(i+1)+(j+1) = d-i+j by omega,pow_succ']
      ring
    rw [hs,pow_succ']
    simp
    ring
  · intro g h
    suffices ∀ n ≤ d, (∑ i ∈ range n, g i*q i) = 0 → ∀ i < n, g i = 0 from
      this d le_rfl h
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hs i hi
      rw [sum_range_succ] at hs
      have hz : g n = 0 := hmin n hn (g n) (by
        have hh : P (-W.a) n (∑ i ∈ range n, g i*q i) := by
          apply P.sum
          intro j hj
          have hp := P.power (a:=-W.a) (mem_range.mp hj)
          have hr := hp.sub ((hlow j).mono (mem_range.mp hj).le)
          rw [sub_sub_cancel] at hr
          exact hr.mul _
        convert ((hlow n).mul (g n)).sub hh using 1
        linarith)
      rcases (show i ≤ n by omega).eq_or_lt with he|he
      · rwa [he]
      · simp [hz] at hs
        exact ih (by omega) hs i he

end Letac.AP
