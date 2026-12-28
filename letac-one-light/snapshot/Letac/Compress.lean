module
public import Letac.Stage
import Letac.StageMatrix

/-! Compression and iteration of the equal-run theorem. At each stage the
unit terms sample the sums over the preceding digits. The light term keeps
sampling the original partner. -/
public section
noncomputable section
namespace Letac.Stage
open Finset
variable (D : Stage)

private theorem regroup (f : ℕ → ℝ) (q L : ℕ) :
    (∑ i ∈ range (q*L), f i) = ∑ j ∈ range q, ∑ k ∈ range L, f (j*L+k) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem block_indices {L q : ℕ} (sz : D.p+1 = (q+1)*L)
    {j k : ℕ} (hj : j ≤ q) (hk : k < L) : j*L+k ≤ D.p := by
  have h := Nat.mul_le_mul_right L hj
  rw [Nat.succ_mul] at sz
  omega

private theorem progression {L q : ℕ} (sz : D.p+1 = (q+1)*L)
    (pat : ∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ ¬ L ∣ i+1) :
    ∀ j ≤ q, ∀ k < L, D.u (j*L+k) = D.u (j*L) + (k:ℤ)*D.r := by
  intro j hj k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx := D.block_indices sz hj hk
    have hnd : ¬ L ∣ j*L+k+1 := by
      rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (dvd_mul_left L j)]
      exact fun hd => hk.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)
    rw [← Nat.add_assoc, (pat _ (by omega)).mpr hnd, ih (by omega),
      Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- Compress all the runs into the unit-term samples. -/
private theorem compress {L q : ℕ} (hl : 2 ≤ L) (hq : 1 ≤ q)
    (sz : D.p+1 = (q+1)*L)
    (runs : ∀ j ≤ q, ∀ k < L, D.u (j*L+k) = D.u (j*L) + (k:ℤ)*D.r) :
    ∃ E : Stage, E.p = q ∧ E.u = fun j => D.u (j*L) := by
  let V (n : ℤ) := ∑ k ∈ range L, D.v (n-(k:ℤ)*D.r)
  have Vn (n : ℤ) : 0 ≤ V n := sum_nonneg (fun _ _ => D.vn _)
  have Vf (n : ℤ) : (∑ j ∈ range (q+1), V (n-D.u (j*L))) + D.a*D.b (n-D.t) = D.mass n := by
    unfold mass
    rw [sz, regroup]
    refine congrArg (· + D.a*D.b (n-D.t)) (sum_congr rfl ?_)
    intro j hj
    refine sum_congr rfl ?_
    intro k hk
    rw [runs j (Nat.le_of_lt_succ (mem_range.mp hj)) k (mem_range.mp hk), sub_add_eq_sub_sub]
  have Vle (n : ℤ) : D.b n ≤ V n := by
    have h := single_le_sum (f := fun k : ℕ => D.v (n-(k:ℤ)*D.r)) (fun _ _ => D.vn _)
      (show 0 ∈ range L from mem_range.mpr (by omega))
    exact (D.le _).trans (by simpa [V] using h)
  have Vb (n : ℤ) : V n ≤ 1 := by
    have h := single_le_sum (f := fun j => V (n-D.u (j*L))) (fun _ _ => Vn _)
      (show 0 ∈ range (q+1) by simp)
    rw [zero_mul, D.u0, sub_zero] at h
    have hm := D.mass_le n
    rw [← Vf] at hm
    exact h.trans ((le_add_of_nonneg_right (mul_nonneg D.ha.le (D.bn _))).trans hm)
  have Vbin {n : ℤ} (hn : n < D.t) : V n = 0 ∨ V n = 1 := by
    by_cases he : V n = 1
    · exact Or.inr he
    left
    apply sum_eq_zero
    intro k hk
    have hk0 : 0 ≤ (k:ℤ)*D.r := mul_nonneg (by omega) D.hr.le
    apply (D.vbinary (by omega : n-(k:ℤ)*D.r < D.t)).resolve_right
    intro hu
    have h := single_le_sum (f := fun i : ℕ => D.v (n-(i:ℤ)*D.r)) (fun _ _ => D.vn _) hk
    rw [hu] at h
    exact he (le_antisymm (Vb n) h)
  have hidx {j : ℕ} (hj : j ≤ q) : j*L ≤ D.p := D.block_indices sz hj (by omega : 0 < L)
  have hsym (j : ℕ) (hj : j ≤ q) :
      D.u ((q-j)*L) = D.u (q*L) - D.u (j*L) := by
    have hh := D.symm (j*L) (hidx hj)
    have hqj := Nat.mul_le_mul_right L hj
    have hs := sz
    rw [Nat.succ_mul] at hs
    have hid : D.p-j*L = (q-j)*L+(L-1) := by rw [Nat.sub_mul]; omega
    have ht : D.p = q*L+(L-1) := by omega
    rw [hid, runs _ (by omega) _ (by omega), ht, runs _ le_rfl _ (by omega)] at hh
    omega
  have hor : D.u (q*L) ≤ 2*D.t := by
    rcases (hidx le_rfl).eq_or_lt with he | ht
    · rw [he]; exact D.orient
    · exact (D.inc ht le_rfl).le.trans D.orient
  let E : Stage := { D with
    p := q
    hp := hq
    u := fun j => D.u (j*L)
    v := V
    u0 := by simpa using D.u0
    inc := fun hi hk => D.inc (Nat.mul_lt_mul_of_pos_right hi (by omega)) (hidx hk)
    symm := hsym
    orient := hor
    off := fun _ hj => D.off _ (hidx hj)
    v0 := le_antisymm (Vb _) (by simpa [D.b0] using Vle 0)
    le := Vle
    bound := Vb
    neg := fun n hn => sum_eq_zero fun k _ => D.neg _ (by
      have : 0 ≤ (k:ℤ)*D.r := mul_nonneg (by omega) D.hr.le
      omega)
    vbinary := Vbin
    flat := fun n => by rw [Vf]; exact D.flat n }
  exact ⟨E,rfl,rfl⟩

private theorem separation {L q : ℕ} (hl : 2 ≤ L) (sz : D.p+1 = (q+1)*L)
    (pat : ∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ ¬ L ∣ i+1) :
    ∀ j < q, D.u (j*L) + (L:ℤ)*D.r < D.u ((j+1)*L) := by
  intro j hj
  let i := j*L+(L-1)
  have hi : i+1 = (j+1)*L := by unfold i; rw [Nat.succ_mul]; omega
  have hip : i < D.p := by
    have : (j+1)*L ≤ D.p := D.block_indices sz (show j+1 ≤ q from hj) (by omega : 0 < L)
    omega
  have hlt : D.u i + D.r < D.u (i+1) :=
    (D.step _ hip).lt_of_ne (fun he => (pat _ hip).mp he.symm
      (by rw [hi]; exact dvd_mul_left _ _))
  have hh : D.u i = D.u (j*L) + ((L-1:ℕ):ℤ)*D.r :=
    D.progression sz pat j hj.le _ (by omega)
  rw [hi, hh, Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul] at hlt
  omega

/-- Equal-length runs at every stage give the full mixed-radix structure. -/
theorem layers (h : ∀ E : Stage, ∃ L : ℕ, 2 ≤ L ∧ L ∣ E.p+1 ∧
    ∀ i < E.p, E.u (i+1) = E.u i + E.r ↔ ¬ L ∣ i+1) : Layers D.u D.p := by
  suffices ∀ n : ℕ, ∀ E : Stage, E.p ≤ n → Layers E.u E.p from this D.p D le_rfl
  intro n
  induction n with
  | zero =>
    intro E hn
    have := E.hp
    omega
  | succ n ih =>
    intro E hn
    obtain ⟨L,hl,⟨m,hm⟩,pat⟩ := h E
    rw [Nat.mul_comm] at hm
    cases m with
    | zero => simp at hm
    | succ q =>
      by_cases hq : q = 0
      · subst q
        rw [Nat.zero_add, one_mul] at hm
        refine Layers.last E.hp E.u0 E.hr (fun i hi => (pat _ hi).mpr ?_)
        exact fun hd => (show i+1 < L by omega).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)
      have hqp : 1 ≤ q := Nat.pos_of_ne_zero hq
      have runs := E.progression hm pat
      refine Layers.split hl hqp hm E.hr runs (E.separation hl hm pat) ?_
      obtain ⟨F,hp,hu⟩ := E.compress hl hqp hm runs
      have hfn : F.p ≤ n := by
        have := Nat.mul_le_mul_left (q+1) hl
        omega
      rw [← hu, ← hp]
      exact ih F hfn

end Letac.Stage
