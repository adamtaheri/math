module
public import Letac.AP.Prefix

/-! Simultaneous reflection of the two factors in the one-light case. -/
public section
noncomputable section
namespace Letac.Raw
open Finset
variable (D : Raw)

/-- The highest attained sum receives just the product of the top weights. -/
private theorem top_unit : ∃ N : ℤ, D.b N = 1 ∧ ∀ j, N < j → D.b j = 0 := by
  obtain ⟨M,hM⟩ := D.finite
  let S := (range (M.toNat+1)).filter fun k : ℕ => 0 < D.b k
  have hs : S.Nonempty := ⟨0, by simp [S,D.b0]⟩
  let N : ℤ := S.max' hs
  have hp : 0 < D.b N := (mem_filter.mp (S.max'_mem hs)).2
  have hz (j : ℤ) (hj : N < j) : D.b j = 0 := by
    by_cases h : M < j
    · exact hM j h
    by_contra hne
    have hn : 0 ≤ N := by unfold N; omega
    have hmem : j.toNat ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ j)]
      exact lt_of_le_of_ne (D.bn j) (Ne.symm hne)⟩
    have hmax : j.toNat ≤ S.max' hs := S.le_max' _ hmem
    unfold N at hj
    omega
  have hmass : (∑ i ∈ range (D.p+1), D.b (D.u D.p+N-D.u i)) + D.a*D.b (D.u D.p+N-D.t) = D.b N := by
    have ht := D.lt_end
    rw [sum_eq_single_of_mem D.p (by simp), add_sub_cancel_left,
      hz (D.u D.p+N-D.t) (by omega), mul_zero, add_zero]
    intro i hi hne
    have := mem_range.mp hi
    have := D.inc (i := i) (k := D.p) (by omega) le_rfl
    exact hz _ (by omega)
  have hh := D.flat (D.u D.p+N)
  rw [hmass] at hh
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  exact ⟨N,hh.resolve_left hp.ne',hz⟩

/-- Reflecting both factors sends the total n to N + m − n. -/
private theorem reverse_flat (N n : ℤ) :
    (∑ i ∈ range (D.p+1), D.b (N-(n-D.flip i))) +
      D.a * D.b (N-(n-(D.u D.p-D.t))) ∈ ({0,1} : Set ℝ) := by
  have hs : (∑ i ∈ range (D.p+1), D.b (N-(n-D.flip i))) =
      ∑ i ∈ range (D.p+1), D.b (N+D.u D.p-n-D.u i) := by
    refine sum_bij (fun i _ => D.p-i) (fun _ _ => mem_range.mpr (by omega)) ?_ ?_ ?_
    · intro i hi k hk he
      simp only [mem_range] at hi hk
      omega
    · intro i hi
      have := mem_range.mp hi
      exact ⟨D.p-i,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      unfold flip
      congr 1
      omega
  rw [hs, show N-(n-(D.u D.p-D.t)) = N+D.u D.p-n-D.t by omega]
  exact D.flat _

theorem reverse_exists :
    ∃ E : Raw, E.u = D.flip ∧ E.p = D.p ∧ E.t = D.u D.p-D.t ∧ E.a = D.a := by
  obtain ⟨N,hN,hz⟩ := D.top_unit
  have hr := D.lt_end
  have ht := D.ht
  let E : Raw := { D with
    u := D.flip
    u0 := by simp [flip]
    inc := by
      intro i k hi hk
      unfold flip
      exact sub_lt_sub_left (D.inc (by omega : D.p-k < D.p-i) (by omega)) _
    t := D.u D.p-D.t
    b := fun j => D.b (N-j)
    ht := by omega
    lt_end := by simp [flip,D.u0]; omega
    off := fun i hi he => D.off (D.p-i) (by omega) (by unfold flip at he; omega)
    b0 := by simpa using hN
    bn := fun _ => D.bn _
    bound := fun _ => D.bound _
    neg := fun _ hj => hz _ (by omega)
    finite := ⟨N,fun _ hj => D.neg _ (by omega)⟩
    flat := D.reverse_flat N }
  exact ⟨E,rfl,rfl,rfl,rfl⟩

theorem diff_zero (i : ℕ) (hi : i ≤ D.p) (j : ℕ) (hj : j ≤ D.p) (hne : i ≠ j) :
    D.b (D.u i - D.u j) = 0 := by
  have h := AP.meter (D.u i) hi hj hne
  rw [sub_self,D.b0] at h
  have := mul_nonneg D.ha.le (D.bn (D.u i - D.t))
  linarith [D.bn (D.u i - D.u j)]

theorem off_center : 2*D.t ≠ D.u D.p := by
  intro h
  have hz := (AP.origin D le_rfl (by have := D.hp;omega)).2
  rw [show D.u D.p-D.t=D.t by omega] at hz
  exact (AP.tpos D).ne' hz

theorem orient_symmetry (hall : ∀ W : Raw, 2*W.t < W.u W.p →
    ∀ i ≤ W.p, W.u (W.p-i) = W.u W.p-W.u i) :
    ∀ i ≤ D.p, D.u (D.p-i) = D.u D.p-D.u i := by
  rcases lt_or_gt_of_ne D.off_center with h|h
  · exact hall D h
  obtain ⟨E,hu,hp,ht,-⟩ := D.reverse_exists
  have htop : E.u E.p = D.u D.p := by simp [hu,hp,flip,D.u0]
  intro i hi
  have he := hall E (by omega) i (by omega)
  rw [htop,hp,hu] at he
  unfold flip at he
  rw [Nat.sub_sub_self hi] at he
  omega

end Letac.Raw
