import RealBound.ShellEq
import RealBound.Off

/-! Away from D = 0, the two coordinates of every guard agree, and that
common value is independent of the guard. This reduces all such solutions
to the finite family in `off_finite`. -/

namespace «GL».Excess
variable {k n : ℕ}

private lemma guard_unique {D r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : D*r = 1 - 2*r^2) (g : D*s = 1 - 2*s^2) : r = s := by
  have hp : 0 < D + 2*r := by
    apply pos_of_mul_pos_left _ hr.le
    nlinarith
  have hh : (D + 2*r + 2*s)*(r-s) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by linarith))

noncomputable def zeroGap (k n : ℕ) (δ : ℝ) : DataIx k n → ℝ :=
  fun p => δ * test p.2 0 1

lemma zeroGap_bounds (hk : 1 ≤ k) (hn : 2 ≤ n) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ 1/4) :
    4 ≤ G k ∧ (∀ p, 0 ≤ zeroGap k n δ p ∧ zeroGap k n δ p ≤ 1/4) ∧
      ∃ p, zeroGap k n δ p = 0 := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  have hG : 4 ≤ G k := by
    unfold G
    linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk]
  let c : DataIx k n → ℝ := fun p => δ * test p.2 0 1
  have hc (p : DataIx k n) : 0 ≤ c p ∧ c p ≤ 1/4 := by
    have h := test_bounds hn p.2 0
    rw [show grid (0 : Fin n) = 0 by simp [grid]] at h
    refine ⟨mul_nonneg hd.le h.1, ?_⟩
    exact (mul_le_of_le_one_right hd.le h.2).trans hu
  have hz : ∃ p, c p = 0 := ⟨(0,0),by simp [c, test_zero]⟩
  exact ⟨hG,hc,hz⟩

/-- Recover the positive vector by repeating the common guard value. -/
noncomputable def otherEquiv (k n : ℕ) (δ : ℝ) :
    OffFamily (G k) (zeroGap k n δ) ≃ {x : Vec k n // ∃ D : ℝ, D ≠ 0 ∧ Good δ D x} := by
  let c := zeroGap k n δ
  let restore : ℝ × ℝ × (DataIx k n → ℝ) → Vec k n :=
    fun p => Sum.elim (fun _ => p.2.1) p.2.2
  have good (p : OffFamily (G k) c) : ∃ D : ℝ, D ≠ 0 ∧ Good δ D (restore p.val) := by
    rcases p with ⟨⟨D,r,y⟩,hr,hy,hD,hq,he,hm⟩
    let x := restore (D,r,y)
    have hguard : guards x = G k * r := by
      unfold guards G
      change ∑ _j : Option (Fin k), (r + r) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨D,hD,?_,?_,?_,?_,?_⟩
    · rintro (j|p)
      · exact hr
      · exact hy p
    · change guards x + (∑ p, y p)/(100*N k n^2) = Z k n
      rw [hguard]
      exact hm
    · intro j
      change D*r = 1-2*r*r
      linarith
    · intro j
      change D*r = 1-2*r*r
      linarith
    · intro p
      change (y p-1)^2 - δ * test p.2 ((r+r)-(r+r)) 1 = D * y p
      rw [sub_self]
      exact he p
  refine Equiv.ofBijective (fun p => ⟨restore p.val,good p⟩) ⟨?_,?_⟩
  · rintro ⟨⟨D,r,y⟩,hr,_,_,hD,_⟩ ⟨⟨E,s,z⟩,_,_,_,hE,_⟩ he
    have eq : restore (D,r,y) = restore (E,s,z) := congrArg Subtype.val he
    have hrs : r = s := congrFun eq (.inl (none,true))
    have hyz : y = z := funext fun p => congrFun eq (.inr p)
    subst s
    subst z
    have hde : D = E := mul_right_cancel₀ hr.ne' (hD.trans hE.symm)
    subst E
    rfl
  rintro ⟨x,⟨D,hD,hx,hm,hl,hr,he⟩⟩
  have eq (j) : right x j = left x j :=
    mul_left_cancel₀ hD ((hr j).trans (hl j).symm)
  have hq (j) : D * left x j = 1 - 2 * left x j ^ 2 := by
    rw [hl j, eq j]
    ring
  have constL (j) : left x j = left x none :=
    guard_unique (hx _) (hx _) (hq j) (hq none)
  have constR (j) : right x j = left x none := (eq j).trans (constL j)
  have hguard : guards x = G k * left x none := by
    unfold guards G
    simp_rw [constR, constL]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨⟨(D,left x none,entry x), ⟨hx _, fun p => hx _, hD, hq none, ?_, ?_⟩⟩, ?_⟩
  · intro p
    have hh : gap x p.1 = 0 := by simp only [gap,constL (some p.1),constR,sub_self]
    simpa only [hh,c,zeroGap] using he p
  · unfold total at hm
    rw [hguard] at hm
    exact hm
  apply Subtype.ext
  exact vec_ext (fun j => (constL j).symm) (fun j => (constR j).symm) (fun _ => rfl)

/-- There are finitely many normalized positive vectors at nonzero levels. -/
theorem other_finite (hk : 1 ≤ k) (hn : 2 ≤ n) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) :
    {x : Vec k n | ∃ D : ℝ, D ≠ 0 ∧ Good δ D x}.Finite := by
  haveI : NeZero k := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hG',hc,hz⟩ := zeroGap_bounds hk hn hd hu
  have hs := off_finite (G k) hG' (zeroGap k n δ) hc hz
  haveI : Finite (OffFamily (G k) (zeroGap k n δ)) := hs.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (otherEquiv k n δ))

end «GL».Excess
