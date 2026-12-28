module
public import Letac.Boundary

/-! Simultaneous reflection of the two factors in the one-light case. -/
public section
noncomputable section
namespace Letac.One
open Finset
variable (D : One)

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
  have hmass : D.mass (D.u D.p+N) = D.b N := by
    have ht := D.lt_end
    unfold mass
    rw [sum_eq_single_of_mem D.p (by simp), add_sub_cancel_left,
      hz (D.u D.p+N-D.t) (by omega), mul_zero, add_zero]
    intro i hi hne
    have := mem_range.mp hi
    have := D.sep (i := i) (k := D.p) (by omega) le_rfl
    have := D.hr
    exact hz _ (by omega)
  exact ⟨N,hmass.symm.trans (D.eq_one (hp.trans_eq hmass.symm)),hz⟩

/-- Symmetry of the units keeps their labels fixed after reflection and
changes the total n into N + m − n. -/
private theorem reverse_flat (N n : ℤ) :
    (∑ i ∈ range (D.p+1), D.b (N-(n-D.u i))) +
      D.a * D.b (N-(n-(D.u D.p-D.t))) ∈ ({0,1} : Set ℝ) := by
  have hs : (∑ i ∈ range (D.p+1), D.b (N-(n-D.u i))) =
      ∑ i ∈ range (D.p+1), D.b (N+D.u D.p-n-D.u i) := by
    refine sum_bij (fun i _ => D.p-i) (fun _ _ => mem_range.mpr (by omega)) ?_ ?_ ?_
    · intro i hi k hk he
      simp only [mem_range] at hi hk
      omega
    · intro i hi
      have := mem_range.mp hi
      exact ⟨D.p-i,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      rw [D.symm i (Nat.le_of_lt_succ (mem_range.mp hi))]
      congr 1
      omega
  rw [hs, show N-(n-(D.u D.p-D.t)) = N+D.u D.p-n-D.t by omega]
  exact D.flat _

theorem reverse_exists (h : 2*D.t < D.u D.p) :
    ∃ E : One, E.u = D.u ∧ E.p = D.p ∧ E.r = D.r ∧ E.t = D.u D.p-D.t ∧ E.a = D.a := by
  obtain ⟨N,hN,hz⟩ := D.top_unit
  have hr := D.hr
  have ht := D.ht
  let E : One := { D with
    t := D.u D.p-D.t
    b := fun j => D.b (N-j)
    ht := by omega
    lt_end := by omega
    off := fun i hi he => D.off (D.p-i) (by omega) (by rw [D.symm i hi]; omega)
    b0 := by simpa using hN
    bn := fun _ => D.bn _
    bound := fun _ => D.bound _
    neg := fun _ hj => hz _ (by omega)
    finite := ⟨N,fun _ hj => D.neg _ (by omega)⟩
    flat := D.reverse_flat N }
  exact ⟨E,rfl,rfl,rfl,rfl,rfl⟩

end Letac.One
