import RealBound.ShellEq

/-! # Finiteness at the neutral level

The gaps belong to finite grids. Given the gaps, each appended
coordinate is determined by one sign. The gaps determine the pair sums
up to translation, and the total fixes this translation. The sum and
product of each pair then determine its entries up to exchanging them.
-/
noncomputable section
namespace «GL».Excess

variable {k n : ℕ} {δ : ℝ}

private theorem signed_square_eq {a b : ℝ} (hs : a ^ 2 = b ^ 2)
    (he : a ≤ 0 ↔ b ≤ 0) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  by_cases ha : a ≤ 0
  · linarith [he.mp ha]
  · linarith [mt he.mpr ha]

private theorem orientation_unique {a b c d : ℝ} (hp : a * b = c * d)
    (hs : a + b = c + d) (ho : a ≤ b ↔ c ≤ d) : a = c ∧ b = d := by
  have hh : (a - b) ^ 2 = (c - d) ^ 2 := by nlinarith [congrArg (fun t : ℝ => t^2) hs]
  have he := signed_square_eq hh (by simpa only [sub_nonpos] using ho)
  constructor <;> linarith

theorem zero_unique {x y : Vec k n} (hx : Good δ 0 x) (hy : Good δ 0 y)
    (hg : gap x = gap y) (hs : ∀ p, entry x p ≤ 1 ↔ entry y p ≤ 1)
    (ho : ∀ j, left x j ≤ right x j ↔ left y j ≤ right y j) : x = y := by
  have hp (j) : left x j * right x j = left y j * right y j := by
    linarith [hx.2.2.1 j, hy.2.2.1 j]
  have he (p) : entry x p = entry y p := by
    have he1 := hx.2.2.2.2 p
    rw [hg] at he1
    have hf : (entry x p - 1)^2 = (entry y p - 1)^2 := by
      linarith [hy.2.2.2.2 p]
    exact sub_left_inj.mp (signed_square_eq hf (by simpa only [sub_nonpos] using hs p))
  let c := (left x none + right x none) - (left y none + right y none)
  have hdif (j) : left x j + right x j = left y j + right y j + c := by
    unfold c
    cases j with
    | none => ring
    | some j =>
      have h := congrFun hg j
      unfold gap at h
      linarith
  have hc : c = 0 := by
    have htot := hx.2.1.trans hy.2.1.symm
    unfold total guards at htot
    simp_rw [he, hdif] at htot
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    have hz : (Fintype.card (Option (Fin k)) : ℝ) * c = 0 := by linarith
    have hpos : 0 < (Fintype.card (Option (Fin k)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hpair (j) := orientation_unique (hp j) (by simpa only [hc,add_zero] using hdif j) (ho j)
  exact vec_ext (fun j => (hpair j).1) (fun j => (hpair j).2) he

theorem zero_gap (hn : 2 ≤ n) (hd : 0 < δ) {x : Vec k n} (hx : Good δ 0 x) (j : Fin k) :
    ∃ i : Fin n, gap x j = grid i := by
  apply (grid_iff hn _).mp
  intro i
  have he := hx.2.2.2.2 (j,i)
  change (entry x (j,i) - 1)^2 - δ * test i (gap x j) 1 = 0 * entry x (j,i) at he
  exact nonneg_of_mul_nonneg_right (by linarith [sq_nonneg (entry x (j,i) - 1)]) hd

theorem zero_finite (_hk : 1 ≤ k) (hn : 2 ≤ n) (hd : 0 < δ) :
    {x : Vec k n | Good δ 0 x}.Finite := by
  let record (x : Vec k n) : (Fin k → ℝ) × (DataIx k n → Bool) × (Option (Fin k) → Bool) :=
    (gap x, (fun p => decide (entry x p ≤ 1)), fun j => decide (left x j ≤ right x j))
  have hgrid : {f : Fin k → ℝ | ∀ j, f j ∈ Set.range (@grid n)}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_range _)
  have hr : (Set.univ : Set ((DataIx k n → Bool) × (Option (Fin k) → Bool))).Finite := Set.finite_univ
  refine Set.Finite.of_injOn (f := record) ?_ ?_ (hgrid.prod hr)
  · intro x hx
    refine ⟨?_, Set.mem_univ _⟩
    intro j
    obtain ⟨i,hi⟩ := zero_gap hn hd hx j
    exact ⟨i,hi.symm⟩
  intro x hx y hy h
  have hh := Prod.mk.inj h
  have hh' := Prod.mk.inj hh.2
  refine zero_unique hx hy hh.1 ?_ ?_
  · intro p
    simpa using congrFun hh'.1 p
  · intro j
    simpa using congrFun hh'.2 j

end «GL».Excess
