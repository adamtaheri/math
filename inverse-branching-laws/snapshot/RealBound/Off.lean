import Mathlib

/-! Finiteness away from the singular level. -/

namespace «GL».Excess
open scoped Classical
variable {I : Type*} [Fintype I]

def OffEq (c : I → ℝ) (G n D r : ℝ) (y : I → ℝ) : Prop :=
  0 < r ∧ (∀ i, 0 < y i) ∧ D ≠ 0 ∧ D * r = 1 - 2 * r ^ 2 ∧
    (∀ i, (y i - 1)^2 - c i = D * y i) ∧
    G * r + (∑ i, y i) / (100 * n^2) = G + 1 / (100 * n)

abbrev OffFamily (G : ℝ) (c : I → ℝ) :=
  {p : ℝ × ℝ × (I → ℝ) // OffEq c G (Fintype.card I) p.1 p.2.1 p.2.2}

private lemma below_top {y c D : ℝ} (hy : 0 < y) (hc : c ≤ 1/4)
    (h : (y - 1)^2 - c = D * y) : y < D + 2 := by
  apply lt_of_mul_lt_mul_left _ hy.le
  nlinarith

private lemma above_low {y c D : ℝ} (hy : 1 < y) (hc : 0 ≤ c)
    (h : (y - 1)^2 - c = D * y) : D + 1 < y := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ y by linarith)
  nlinarith

lemma off_bounds {c : I → ℝ} {G n D r : ℝ} {y : I → ℝ}
    (hG : 4 ≤ G) (hn : n = (Fintype.card I : ℝ)) (hn1 : 1 ≤ n)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4) (hz : ∃ i, c i = 0)
    (h : OffEq c G n D r y) : 10 * G * n < D ∧ ∃ i, 1 < y i := by
  obtain ⟨hr,hy,hD,hDr,he,hm⟩ := h
  obtain ⟨j,hj⟩ := hz
  have hp : 0 < D := by
    have hd : 0 ≤ D * y j := by rw [← he j, hj, sub_zero]; exact sq_nonneg _
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hd (hy j)) (Ne.symm hD)
  have hr' : r < 3/4 := by nlinarith [mul_pos hp hr]
  have hn0 : 0 < n := by linarith
  have hG0 : 0 < G := by linarith
  have hs : G/4*(100*n^2) < ∑ i, y i := by
    apply (lt_div_iff₀ (by positivity)).mp
    linarith [show 0 < 1 / (100*n) by positivity, mul_lt_mul_of_pos_left hr' hG0]
  have hb : ∃ i, 25*G*n < y i := by
    by_contra! h'
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h' i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at hsum
    nlinarith
  obtain ⟨i,hi⟩ := hb
  have hGn := mul_le_mul hG hn1 (by norm_num) hG0.le
  exact ⟨by linarith [below_top (hy i) (hc i).2 (he i)], i, by linarith⟩

private lemma drop {L a b k t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (hk : L ≤ k) (hb : L*b ≤ 1) (he : a*k = t*b) :
    L^2*a ≤ t := by
  rcases le_total a 0 with ha|ha
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans ht
  calc
    _ = L * (a * L) := by ring
    _ ≤ L * (a * k) := by gcongr
    _ = t * (L*b) := by rw [he]; ring
    _ ≤ t * 1 := by gcongr
    _ = t := mul_one _

private lemma off_change {c : I → ℝ} {G n D r E s : ℝ} {y z : I → ℝ}
    (hG : 4 ≤ G) (hn1 : 1 ≤ n) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4)
    (h : OffEq c G n D r y) (g : OffEq c G n E s z)
    (hD : 10 * G * n < D) (hle : D ≤ E) (hsame : ∀ i, 1 < y i ↔ 1 < z i) :
    400*G*n^2*(r-s) ≤ E-D ∧
    (∀ i, 4*n*(y i-z i) ≤ E-D) ∧
    (∀ i, 1 < y i → E-D ≤ z i-y i) := by
  obtain ⟨hr,hy,_,hDr,he,_⟩ := h
  obtain ⟨hs,hz,_,hEs,hf,_⟩ := g
  have hn0 : 0 < n := by linarith
  have hG0 : 0 < G := by linarith
  have hL : 0 < 10*G*n := by positivity
  have hh (i : I) (hi : 1 < y i) : E-D ≤ z i-y i := by
    have hj := (hsame i).mp hi
    have hk : 0 < z i + y i - E - 2 := by
      linarith [above_low hj (hc i).1 (hf i)]
    apply le_of_mul_le_mul_right _ hk
    have hb := below_top (hz i) (hc i).2 (hf i)
    nlinarith [he i, hf i, mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hb.le)]
  refine ⟨?_, ?_, hh⟩
  · have hb : (10*G*n)^2*(r-s) ≤ E-D := by
      apply drop hL (sub_nonneg.mpr hle) (k := D + 2 * (r+s)) (b := s)
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_right (hD.le.trans hle) hs.le]
      · nlinarith
    rcases le_total (r-s) 0 with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans (sub_nonneg.mpr hle)
    have hk : 400*G*n^2 ≤ (10*G*n)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hG (show 0 ≤ G * n^2 by positivity)]
    exact (mul_le_mul_of_nonneg_right hk ha).trans hb
  intro i
  by_cases hi : 1 < y i
  · have hu := hh i hi
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
      (sub_nonneg.mpr hle)
  have hj : z i ≤ 1 := le_of_not_gt (mt (hsame i).mpr hi)
  have hb : (10*G*n)^2*(y i - z i) ≤ E-D := by
    apply drop hL (sub_nonneg.mpr hle) (k := D + 2 - y i - z i) (b := z i)
    · linarith
    · nlinarith [hf i, mul_le_mul_of_nonneg_right (hD.le.trans hle) (hz i).le,
        (hc i).1, mul_le_mul_of_nonneg_left hj (hz i).le, hz i]
    · nlinarith [he i, hf i]
  rcases le_total (y i - z i) 0 with ha|ha
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans (sub_nonneg.mpr hle)
  have hk : 4*n ≤ (10*G*n)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hG hn0.le, sq_nonneg (10*G*n-1)]
  exact (mul_le_mul_of_nonneg_right hk ha).trans hb

private lemma off_order {c : I → ℝ} {G n D r E s : ℝ} {y z : I → ℝ}
    (hG : 4 ≤ G) (hn : n = (Fintype.card I : ℝ)) (hn1 : 1 ≤ n)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4) (hz : ∃ i, c i = 0)
    (h : OffEq c G n D r y) (g : OffEq c G n E s z)
    (hsame : ∀ i, 1 < y i ↔ 1 < z i) : E ≤ D := by
  by_contra! hlt
  have hn0 : 0 < n := by linarith
  obtain ⟨hD,i,hi⟩ := off_bounds hG hn hn1 hc hz h
  obtain ⟨h₁,h₂,h₃⟩ := off_change hG hn1 hc h g hD hlt.le hsame
  -- At a high coordinate the gain alone exceeds the other losses combined.
  have hsum := Finset.single_le_sum
    (f := fun j => (E - D) - 4*n*(y j - z j))
    (fun j _ => sub_nonneg.mpr (h₂ j)) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← hn, ← Finset.mul_sum] at hsum
  have hm : (∑ j, z j) - (∑ j, y j) = G*(r-s)*(100*n^2) := by
    apply (div_eq_iff (by positivity : 100*n^2 ≠ 0)).mp
    rw [sub_div]
    linarith [h.2.2.2.2.2, g.2.2.2.2.2]
  have hb : 4 * ((∑ j, z j) - (∑ j, y j)) ≤ E - D := by
    rw [hm]
    linarith
  linarith [mul_le_mul_of_nonneg_left (h₃ i hi) hn0.le,
    mul_le_mul_of_nonneg_left hb hn0.le, mul_pos hn0 (sub_pos.mpr hlt)]

lemma off_le {c : I → ℝ} {G n D r E s : ℝ} {y z : I → ℝ}
    (hG : 4 ≤ G) (hn : n = (Fintype.card I : ℝ)) (hn1 : 1 ≤ n)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1/4) (hz : ∃ i, c i = 0)
    (h : OffEq c G n D r y) (g : OffEq c G n E s z)
    (hsame : ∀ i, 1 < y i ↔ 1 < z i) : (D,r,y) ≤ (E,s,z) := by
  have hn0 : 0 < n := by linarith
  have hG0 : 0 < G := by linarith
  have hDE := off_order hG hn hn1 hc hz g h (fun i => (hsame i).symm)
  have hED := off_order hG hn hn1 hc hz h g hsame
  have hD := (off_bounds hG hn hn1 hc hz h).1
  obtain ⟨h₁,h₂,_⟩ := off_change hG hn1 hc h g hD hDE hsame
  refine ⟨hDE,?_,fun i => ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 400*G*n^2 by positivity)
    linarith
  · apply le_of_mul_le_mul_left _ (show 0 < 4*n by positivity)
    linarith [h₂ i]

/-- A solution away from the exceptional level is determined by the set of
indices where the upper root is used. -/
theorem off_finite [Nonempty I] (G : ℝ) (hG : 4 ≤ G)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 / 4) (hz : ∃ i, c i = 0) :
    {p : ℝ × ℝ × (I → ℝ) |
      0 < p.2.1 ∧ (∀ i, 0 < p.2.2 i) ∧ p.1 ≠ 0 ∧
      p.1 * p.2.1 = 1 - 2 * p.2.1 ^ 2 ∧
      (∀ i, (p.2.2 i - 1)^2 - c i = p.1 * p.2.2 i) ∧
      G * p.2.1 + (∑ i, p.2.2 i) / (100 * (Fintype.card I : ℝ)^2) =
        G + 1 / (100 * (Fintype.card I : ℝ))}.Finite := by
  have hn1 : 1 ≤ (Fintype.card I : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let f : ℝ × ℝ × (I → ℝ) → Set I := fun p => {i | 1 < p.2.2 i}
  refine Set.Finite.of_injOn (f := f) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro ⟨D,r,y⟩ h ⟨E,s,z⟩ g he
  have hsame (i : I) : 1 < y i ↔ 1 < z i := Set.ext_iff.mp he i
  exact le_antisymm (off_le hG rfl hn1 hc hz h g hsame)
    (off_le hG rfl hn1 hc hz g h (fun i => (hsame i).symm))

end «GL».Excess

