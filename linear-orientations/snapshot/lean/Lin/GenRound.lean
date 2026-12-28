import Lin.Round

/-! # Iterative rounding with classes and weights

A base of a matroid is chosen from a fractional one such that the chosen elements of one column belong to one class, and the
row `q` is violated by at most `a q`. The element `e` gives the share `α (row e)` of its token to its column and the rest to its row.
Rows with `α q = 1` have no constraint. -/

open Finset

namespace Lin

section GenRound
variable {Z P Q C : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq P] [DecidableEq Q]

omit [Fintype Z] in
/-- Fewer than `|E|` homogeneous linear conditions have a nonzero solution supported on `E`. -/
theorem exists_kernel_weighted (E : Finset Z) (F : Finset (Z → ℝ)) (h : F.card < E.card) :
    ∃ y : Z → ℝ, y ≠ 0 ∧ (∀ e ∉ E, y e = 0) ∧ ∀ f ∈ F, ∑ e ∈ E, f e * y e = 0 := by
  classical
  let ext0 : (E → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun v e => if h : e ∈ E then v ⟨e, h⟩ else 0
      map_add' := fun v w => by ext e; by_cases h : e ∈ E <;> simp [h]
      map_smul' := fun c v => by ext e; by_cases h : e ∈ E <;> simp [h] }
  let L : (E → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun v f => ∑ e ∈ E, f.1 e * ext0 v e
      map_add' := fun v w => by ext f; simp [sum_add_distrib, mul_add]
      map_smul' := fun c v => by
        ext f; simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun _ _ => by ring }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨ext0 v, fun h0 => hv0 ?_, fun e he => ?_, fun S hS => ?_⟩
  · ext e
    have := congrFun h0 e.1
    simpa [ext0] using this
  · simp [ext0, he]
  · exact congrFun (LinearMap.mem_ker.1 hv) ⟨S, hS⟩

/-- The points of the current polytope. -/
structure GFeas (col : Z → P) (row : Z → Q) (α : Q → ℝ) (lam : ℝ) (ρ : RankFn Z) (E : Finset Z) (CC : Finset P)
    (RR : Finset Q) (b : Q → ℤ) (x : Z → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  supp : ∀ e ∉ E, x e = 0
  ind : ∀ A : Finset Z, ∑ e ∈ A, x e ≤ ρ.r A
  tot : ∑ e ∈ E, x e = ρ.r E
  hcol : ∀ p ∈ CC, ∑ e ∈ E.filter (col · = p), α (row e) * x e ≤ lam
  hrow : ∀ q ∈ RR, ∑ e ∈ E.filter (row · = q), x e ≤ b q

variable {col : Z → P} {row : Z → Q} {cls : Z → C} {α : Q → ℝ} {a : Q → ℕ} {lam : ℝ} {ρ : RankFn Z} {E : Finset Z}
    {CC : Finset P} {RR : Finset Q} {b : Q → ℤ} {x : Z → ℝ}

omit [Fintype Z] in
theorem GFeas.le_one (h : GFeas col row α lam ρ E CC RR b x) (e : Z) : x e ≤ 1 := by
  have h1 := h.ind {e}
  rw [sum_singleton] at h1
  have : (ρ.r {e} : ℝ) ≤ 1 := by exact_mod_cast ρ.single e
  linarith

omit [Fintype Z] in
theorem isClosed_gfeas : IsClosed {x : Z → ℝ | GFeas col row α lam ρ E CC RR b x} := by
  have : {x : Z → ℝ | GFeas col row α lam ρ E CC RR b x} =
      {x | ∀ e, 0 ≤ x e} ∩ {x | ∀ e, e ∉ E → x e = 0} ∩ {x | ∀ A : Finset Z, ∑ e ∈ A, x e ≤ (ρ.r A : ℝ)} ∩
      {x | ∑ e ∈ E, x e = (ρ.r E : ℝ)} ∩ {x | ∀ p, p ∈ CC → ∑ e ∈ E.filter (col · = p), α (row e) * x e ≤ lam} ∩
      {x | ∀ q, q ∈ RR → ∑ e ∈ E.filter (row · = q), x e ≤ (b q : ℝ)} := by
    ext x
    constructor
    · rintro ⟨a, b, c, d, e, f⟩; exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
    · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩; exact ⟨a, b, c, d, e, f⟩
  rw [this]
  simp only [Set.ofPred_forall]
  refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun e => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun e => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

omit [Fintype Z] in
theorem isCompact_gfeas : IsCompact {x : Z → ℝ | GFeas col row α lam ρ E CC RR b x} :=
  (isCompact_Icc (a := (0 : Z → ℝ)) (b := 1)).of_isClosed_subset isClosed_gfeas
    fun _ hx => ⟨hx.nonneg, hx.le_one⟩

/-- The extreme point argument: if no variable is `0` or `1` some constraint can be dropped. -/
theorem no_extreme_gen (hα0 : ∀ q, 0 < α q) (hα1 : ∀ q, α q ≤ 1) (hαa : ∀ q, α q < 1 → 1 < (1 - α q) * (a q + 1)) (hlam : lam < 1)
    (hcomp : ∀ g g', col g = col g' → cls g ≠ cls g' → lam + 1 ≤ α (row g) + α (row g'))
    (hEne : E.Nonempty) (h : GFeas col row α lam ρ E CC RR b x)
    (hext : x ∈ Set.extremePoints ℝ {x : Z → ℝ | GFeas col row α lam ρ E CC RR b x})
    (h0 : ∀ e ∈ E, x e ≠ 0) (h1 : ∀ e ∈ E, x e ≠ 1)
    (hC : ∀ p ∈ CC, ∃ g ∈ E, ∃ g' ∈ E, col g = p ∧ col g' = p ∧ cls g ≠ cls g') (hRα : ∀ q ∈ RR, α q < 1)
    (hR : ∀ q ∈ RR, b q + a q + 1 ≤ ((E.filter (row · = q)).card : ℤ)) : False := by
  classical
  have hpos : ∀ e ∈ E, 0 < x e := fun e he => lt_of_le_of_ne (h.nonneg e) (h0 e he).symm
  have hlt : ∀ e ∈ E, x e < 1 := fun e he => lt_of_le_of_ne (h.le_one e) (h1 e he)
  -- tight sets
  have hmod : ∀ A B : Finset Z, ∑ e ∈ A, x e = ρ.r A → ∑ e ∈ B, x e = ρ.r B →
      ∑ e ∈ A ∩ B, x e = ρ.r (A ∩ B) ∧ ∑ e ∈ A ∪ B, x e = ρ.r (A ∪ B) := by
    intro A B hA hB
    have e1 := sum_union_inter (s₁ := A) (s₂ := B) (f := x)
    have e2 : ((ρ.r (A ∩ B) : ℤ) : ℝ) + ρ.r (A ∪ B) ≤ ρ.r A + ρ.r B := by exact_mod_cast ρ.submod A B
    have e3 := h.ind (A ∩ B)
    have e4 := h.ind (A ∪ B)
    constructor <;> linarith
  obtain ⟨D, hD, hDy⟩ := exists_atoms (fun A => ∑ e ∈ A, x e = ρ.r A) E x (by simp [ρ.empty]) h.tot
    (fun A B hA hB => (hmod A B hA hB).1) (fun A B hA hB => (hmod A B hA hB).2) hpos (fun A hA => ⟨_, hA⟩)
  let Ct := CC.filter fun p => ∑ e ∈ E.filter (col · = p), α (row e) * x e = lam
  let Rt := RR.filter fun q => ∑ e ∈ E.filter (row · = q), x e = b q
  let F : Finset (Z → ℝ) := D.image (fun d e => if e ∈ d then 1 else 0) ∪
    Ct.image (fun p e => if col e = p then α (row e) else 0) ∪ Rt.image (fun q e => if row e = q then 1 else 0)
  have hFc : F.card ≤ D.card + Ct.card + Rt.card :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) card_image_le)
  -- the token count
  have hs : ∑ e ∈ E, (1 - x e) = E.card - ∑ e ∈ E, x e := by simp [sum_sub_distrib]
  have hsplit : ∑ e ∈ E, (1 - x e) = ∑ e ∈ E, α (row e) * (1 - x e) + ∑ e ∈ E, (1 - α (row e)) * (1 - x e) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hAnn : ∀ e, 0 ≤ α (row e) * (1 - x e) := fun e => mul_nonneg (hα0 _).le (by linarith [h.le_one e])
  have hBnn : ∀ e, 0 ≤ (1 - α (row e)) * (1 - x e) := fun e =>
    mul_nonneg (by linarith [hα1 (row e)]) (by linarith [h.le_one e])
  have hcp : ∀ p ∈ Ct, 1 ≤ ∑ e ∈ E.filter (col · = p), α (row e) * (1 - x e) ∧
      ((∀ e ∈ E, α (row e) = 1) → 1 < ∑ e ∈ E.filter (col · = p), α (row e) * (1 - x e)) := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.1 hp
    obtain ⟨g, hg, g', hg', hgp, hgp', hgg⟩ := hC p hp
    have hne : g ≠ g' := fun hh => hgg (by rw [hh])
    have e1 : ∑ e ∈ E.filter (col · = p), α (row e) * (1 - x e) = ∑ e ∈ E.filter (col · = p), α (row e) - lam := by
      rw [← hp', ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have e2 : α (row g) + α (row g') ≤ ∑ e ∈ E.filter (col · = p), α (row e) := by
      rw [← sum_pair (f := fun e => α (row e)) hne]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => (hα0 _).le
      rcases mem_insert.1 he with rfl | he
      · exact mem_filter.2 ⟨hg, hgp⟩
      · rw [mem_singleton.1 he]; exact mem_filter.2 ⟨hg', hgp'⟩
    have e3 := hcomp g g' (hgp.trans hgp'.symm) hgg
    refine ⟨by linarith, fun hall => ?_⟩
    rw [hall g hg, hall g' hg'] at e2
    linarith
  have hcs : ∑ p ∈ Ct, ∑ e ∈ E.filter (col · = p), α (row e) * (1 - x e) ≤ ∑ e ∈ E, α (row e) * (1 - x e) :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg fun p _ => sum_nonneg fun e _ => hAnn e
  have hrs : ∑ q ∈ Rt, ∑ e ∈ E.filter (row · = q), (1 - α (row e)) * (1 - x e) ≤ ∑ e ∈ E, (1 - α (row e)) * (1 - x e) :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg fun p _ => sum_nonneg fun e _ => hBnn e
  have hrp : ∀ q ∈ Rt, 1 < ∑ e ∈ E.filter (row · = q), (1 - α (row e)) * (1 - x e) := by
    intro q hq
    obtain ⟨hq, hq'⟩ := mem_filter.1 hq
    have e1 : ∑ e ∈ E.filter (row · = q), (1 - α (row e)) * (1 - x e) = (1 - α q) * ((E.filter (row · = q)).card - b q) := by
      rw [← hq', sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], ← mul_sum, sum_sub_distrib]
      simp
    have e2 : (b q : ℝ) + a q + 1 ≤ (E.filter (row · = q)).card := by exact_mod_cast hR q hq
    rw [e1]
    refine (hαa q (hRα q hq)).trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hα1 q]))
  have hc : (Ct.card : ℝ) ≤ ∑ p ∈ Ct, ∑ e ∈ E.filter (col · = p), α (row e) * (1 - x e) := by
    have := sum_le_sum fun p hp => (hcp p hp).1
    simpa using this
  have hr : (Rt.card : ℝ) ≤ ∑ q ∈ Rt, ∑ e ∈ E.filter (row · = q), (1 - α (row e)) * (1 - x e) := by
    have := sum_le_sum fun p hp => (hrp p hp).le
    simpa using this
  have htok : (Ct.card : ℝ) + Rt.card < ∑ e ∈ E, (1 - x e) := by
    rw [hsplit]
    rcases Rt.eq_empty_or_nonempty with hR0 | hR0
    · by_cases hall : ∀ e ∈ E, α (row e) = 1
      · have hB0 : (0 : ℝ) ≤ ∑ e ∈ E, (1 - α (row e)) * (1 - x e) := sum_nonneg fun e _ => hBnn e
        have hR1 : (Rt.card : ℝ) = 0 := by rw [hR0]; simp
        rcases Ct.eq_empty_or_nonempty with hC0 | hC0
        · have hC1 : (Ct.card : ℝ) = 0 := by rw [hC0]; simp
          have : 0 < ∑ e ∈ E, α (row e) * (1 - x e) :=
            sum_pos (fun e he => mul_pos (hα0 _) (by linarith [hlt e he])) hEne
          linarith
        · have := sum_lt_sum_of_nonempty hC0 fun p hp => (hcp p hp).2 hall
          simp only [sum_const, nsmul_eq_mul, mul_one] at this
          linarith
      · push Not at hall
        obtain ⟨g, hg, hg'⟩ := hall
        have hR1 : (Rt.card : ℝ) = 0 := by rw [hR0]; simp
        have : 0 < ∑ e ∈ E, (1 - α (row e)) * (1 - x e) :=
          sum_pos' (fun e _ => hBnn e) ⟨g, hg, mul_pos (by linarith [lt_of_le_of_ne (hα1 (row g)) hg']) (by linarith [hlt g hg])⟩
        linarith
    · have := sum_lt_sum_of_nonempty hR0 fun p hp => hrp p hp
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      linarith
  have hcard : F.card < E.card := by
    have hF' : (F.card : ℝ) ≤ D.card + Ct.card + Rt.card := by exact_mod_cast hFc
    have : (F.card : ℝ) < E.card := by linarith
    exact_mod_cast this
  obtain ⟨y, hy0, hyE, hyF⟩ := exists_kernel_weighted E F hcard
  have hsupp : ∀ (z : Z → ℝ) (A : Finset Z), (∀ e ∉ E, z e = 0) → ∑ e ∈ A, z e = ∑ e ∈ A ∩ E, z e := fun z A hz =>
    (sum_subset inter_subset_left fun e he he' => hz e fun hE => he' (mem_inter.2 ⟨he, hE⟩)).symm
  have hyD := hDy y fun d hd => by
    have := hyF _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hd)))
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [hsupp y d hyE, inter_comm, ← filter_mem_eq_inter, sum_filter]
    exact this
  have key : ∀ᶠ t in nhds (0 : ℝ), GFeas col row α lam ρ E CC RR b (fun e => x e + t * y e) := by
    have k1 : ∀ᶠ t in nhds (0 : ℝ), ∀ e, -x e + t * (-y e) ≤ 0 :=
      Filter.eventually_all.2 fun e => ev_le (by linarith [h.nonneg e]) fun hh => by
        rw [hyE e fun he => h0 e he (by linarith)]; simp
    have k2 : ∀ᶠ t in nhds (0 : ℝ), ∀ A : Finset Z, ∑ e ∈ A, x e + t * ∑ e ∈ A, y e ≤ ρ.r A := by
      refine Filter.eventually_all.2 fun A => ev_le (h.ind A) fun hA => ?_
      rw [hsupp y A hyE]
      exact hyD _ inter_subset_right (hmod A E hA h.tot).1
    have k3 : ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ CC, ∑ e ∈ E.filter (col · = p), α (row e) * x e +
        t * ∑ e ∈ E.filter (col · = p), α (row e) * y e ≤ lam := by
      refine (Filter.eventually_all_finset CC).2 fun p hp => ev_le (h.hcol p hp) fun hh => ?_
      have := hyF _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨hp, hh⟩, rfl⟩)))
      simp only [ite_mul, zero_mul] at this
      rwa [← sum_filter] at this
    have k4 : ∀ᶠ t in nhds (0 : ℝ), ∀ q ∈ RR, ∑ e ∈ E.filter (row · = q), x e +
        t * ∑ e ∈ E.filter (row · = q), y e ≤ b q := by
      refine (Filter.eventually_all_finset RR).2 fun p hp => ev_le (h.hrow p hp) fun hh => ?_
      have := hyF _ (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨hp, hh⟩, rfl⟩))
      simp only [ite_mul, one_mul, zero_mul] at this
      rwa [← sum_filter] at this
    filter_upwards [k1, k2, k3, k4] with t k1 k2 k3 k4
    refine ⟨fun e => by linarith [k1 e], fun e he => by simp [h.supp e he, hyE e he], fun A => ?_, ?_,
      fun p hp => ?_, fun q hq => ?_⟩
    · rw [sum_add_distrib, ← mul_sum]; exact k2 A
    · rw [sum_add_distrib, ← mul_sum, hyD E subset_rfl h.tot, h.tot]; simp
    · refine le_trans (le_of_eq ?_) (k3 p hp)
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    · rw [sum_add_distrib, ← mul_sum]; exact k4 q hq
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 key
  have p1 := hb (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have p2 := hb (y := -(δ / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hseg : x ∈ openSegment ℝ (fun e => x e + δ / 2 * y e) (fun e => x e + -(δ / 2) * y e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have := hext.2 p1 p2 hseg
  apply hy0
  ext e
  have h3 := congrFun this e
  have : δ / 2 * y e = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact h

theorem rounding_gen_aux (hα0 : ∀ q, 0 < α q) (hα1 : ∀ q, α q ≤ 1) (hαa : ∀ q, α q < 1 → 1 < (1 - α q) * (a q + 1)) (hlam : lam < 1)
    (hcomp : ∀ g g', col g = col g' → cls g ≠ cls g' → lam + 1 ≤ α (row g) + α (row g')) (n : ℕ) : ∀ (ρ : RankFn Z) (E : Finset Z) (CC : Finset P) (RR : Finset Q)
    (b : Q → ℤ) (x : Z → ℝ), E.card + CC.card + RR.card = n → (∀ q ∈ RR, α q < 1) → GFeas col row α lam ρ E CC RR b x →
    ∃ B ⊆ E, (B.card : ℤ) = ρ.r E ∧ ρ.Indep B ∧ (∀ p ∈ CC, ∀ g ∈ B, ∀ g' ∈ B, col g = p → col g' = p → cls g = cls g') ∧
      ∀ q ∈ RR, ((B.filter (row · = q)).card : ℤ) ≤ b q + a q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ E CC RR b x₀ hn hRα hx₀
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · refine ⟨∅, subset_rfl, by simp [ρ.empty], ρ.indep_empty, by simp, fun q hq => ?_⟩
    have := hx₀.hrow q hq
    simp only [filter_empty, sum_empty] at this
    have : 0 ≤ b q := by exact_mod_cast this
    simp; omega
  by_cases hC : ∀ p ∈ CC, ∃ g ∈ E, ∃ g' ∈ E, col g = p ∧ col g' = p ∧ cls g ≠ cls g'
  swap
  · push Not at hC
    obtain ⟨p, hp, hpc⟩ := hC
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem hp; omega) ρ E (CC.erase p) RR b x₀ rfl hRα
      ⟨hx₀.nonneg, hx₀.supp, hx₀.ind, hx₀.tot, fun q hq => hx₀.hcol q (mem_of_mem_erase hq), hx₀.hrow⟩
    refine ⟨B, hB, h1, h2, fun q hq => ?_, h4⟩
    by_cases hqp : q = p
    · subst hqp
      exact fun g hg g' hg' h h' => hpc g (hB hg) g' (hB hg') h h'
    · exact h3 q (mem_erase.2 ⟨hqp, hq⟩)
  by_cases hR : ∀ q ∈ RR, b q + a q + 1 ≤ ((E.filter (row · = q)).card : ℤ)
  swap
  · push Not at hR
    obtain ⟨p, hp, hpc⟩ := hR
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem hp; omega) ρ E CC (RR.erase p) b x₀ rfl
      (fun q hq => hRα q (mem_of_mem_erase hq))
      ⟨hx₀.nonneg, hx₀.supp, hx₀.ind, hx₀.tot, hx₀.hcol, fun q hq => hx₀.hrow q (mem_of_mem_erase hq)⟩
    refine ⟨B, hB, h1, h2, h3, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have := card_le_card (filter_subset_filter (row · = q) hB)
      omega
    · exact h4 q (mem_erase.2 ⟨hqp, hq⟩)
  obtain ⟨x, hext⟩ := (isCompact_gfeas (col := col) (row := row) (α := α) (lam := lam) (ρ := ρ) (E := E) (CC := CC) (RR := RR)
    (b := b)).extremePoints_nonempty ⟨x₀, hx₀⟩
  have hx : GFeas col row α lam ρ E CC RR b x := hext.1
  by_cases h0 : ∃ e ∈ E, x e = 0
  · obtain ⟨e, he, hxe⟩ := h0
    have hsum : ∑ f ∈ E.erase e, x f = ∑ f ∈ E, x f := sum_erase _ hxe
    have hr : ρ.r (E.erase e) = ρ.r E := by
      refine le_antisymm (ρ.mono (erase_subset _ _)) ?_
      have := hx.ind (E.erase e)
      rw [hsum, hx.tot] at this
      exact_mod_cast this
    have hle : ∀ p : Z → Prop, [DecidablePred p] → ∑ f ∈ (E.erase e).filter p, x f ≤ ∑ f ∈ E.filter p, x f :=
      fun p _ => sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) fun f _ _ => hx.nonneg f
    have hlec : ∀ p : Z → Prop, [DecidablePred p] → ∑ f ∈ (E.erase e).filter p, α (row f) * x f ≤ ∑ f ∈ E.filter p, α (row f) * x f :=
      fun p _ => sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) fun f _ _ =>
        mul_nonneg (hα0 _).le (hx.nonneg f)
    obtain ⟨B, hB, h1, h2⟩ := ih _ (by have := card_erase_lt_of_mem he; omega) ρ (E.erase e) CC RR b x rfl hRα
      ⟨hx.nonneg, fun f hf => by
        by_cases hfe : f = e
        · rw [hfe, hxe]
        · exact hx.supp f fun h => hf (mem_erase.2 ⟨hfe, h⟩), hx.ind, by rw [hsum, hr, hx.tot],
        fun p hp => (hlec _).trans (hx.hcol p hp), fun p hp => (hle _).trans (hx.hrow p hp)⟩
    exact ⟨B, hB.trans (erase_subset _ _), by rw [h1, hr], h2⟩
  by_cases h1 : ∃ e ∈ E, x e = 1
  · obtain ⟨e, he, hxe⟩ := h1
    have hre : ρ.r {e} = 1 := by
      refine le_antisymm (ρ.single e) ?_
      have := hx.ind {e}
      rw [sum_singleton, hxe] at this
      exact_mod_cast this
    let x' : Z → ℝ := Function.update x e 0
    have hx'e : x' e = 0 := Function.update_self ..
    have hx'n : ∀ f, f ≠ e → x' f = x f := fun f hf => Function.update_of_ne hf ..
    have hx'le : ∀ f, x' f ≤ x f := fun f => by
      by_cases hf : f = e
      · rw [hf, hx'e]; exact hx.nonneg e
      · rw [hx'n f hf]
    have hx'0 : ∀ f, 0 ≤ x' f := fun f => by
      by_cases hf : f = e
      · rw [hf, hx'e]
      · rw [hx'n f hf]; exact hx.nonneg f
    have hsum : ∀ A : Finset Z, ∑ f ∈ A, x' f = ∑ f ∈ insert e A, x f - 1 := fun A => by
      rw [← insert_erase (mem_insert_self e A), sum_insert (notMem_erase _ _), hxe, erase_insert_eq_erase]
      rw [← sum_erase A hx'e]
      rw [sum_congr rfl fun f hf => hx'n f (ne_of_mem_erase hf)]
      ring
    have hle : ∀ p : Z → Prop, [DecidablePred p] → ∑ f ∈ (E.erase e).filter p, x' f ≤ ∑ f ∈ E.filter p, x f :=
      fun p _ => (sum_le_sum fun f _ => hx'le f).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) fun f _ _ => hx.nonneg f)
    have hlec : ∀ p : Z → Prop, [DecidablePred p] → ∑ f ∈ (E.erase e).filter p, α (row f) * x' f ≤ ∑ f ∈ E.filter p, α (row f) * x f :=
      fun p _ => (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hx'le f) (hα0 _).le).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) fun f _ _ =>
          mul_nonneg (hα0 _).le (hx.nonneg f))
    have hcole : ∀ p ∈ CC, col e ≠ p := by
      intro p hp hpe
      obtain ⟨g, hg, hgp, hge⟩ : ∃ g ∈ E, col g = p ∧ cls g ≠ cls e := by
        obtain ⟨g, hg, g', hg', hgp, hgp', hgg⟩ := hC p hp
        by_cases h : cls g = cls e
        · exact ⟨g', hg', hgp', fun h' => hgg (h.trans h'.symm)⟩
        · exact ⟨g, hg, hgp, h⟩
      have hne : g ≠ e := fun hh => hge (by rw [hh])
      have hxg : 0 < x g := lt_of_le_of_ne (hx.nonneg g) fun hh => h0 ⟨g, hg, hh.symm⟩
      have a1 := hx.hcol p hp
      have a2 : α (row g) * x g + α (row e) * x e ≤ ∑ e ∈ E.filter (col · = p), α (row e) * x e := by
        rw [← sum_pair (f := fun e => α (row e) * x e) hne]
        refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ => mul_nonneg (hα0 _).le (hx.nonneg f)
        rcases mem_insert.1 hf with rfl | hf
        · exact mem_filter.2 ⟨hg, hgp⟩
        · rw [mem_singleton.1 hf]; exact mem_filter.2 ⟨he, hpe⟩
      have a3 := hcomp g e (hgp.trans hpe.symm) hge
      have a4 := hα1 (row g)
      have a5 := mul_pos (hα0 (row g)) hxg
      rw [hxe] at a2
      linarith
    let b' : Q → ℤ := fun q => if row e = q then b q - 1 else b q
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem he; omega) (ρ.contract e) (E.erase e) CC RR
      b' x' rfl hRα ⟨hx'0, fun f hf => by
        by_cases hfe : f = e
        · rw [hfe, hx'e]
        · rw [hx'n f hfe]; exact hx.supp f fun h => hf (mem_erase.2 ⟨hfe, h⟩),
        fun A => by
          rw [hsum, ρ.contract_r, hre]; push_cast; linarith [hx.ind (insert e A)],
        by rw [hsum, ρ.contract_r, hre, insert_erase he, hx.tot]; push_cast; ring,
        fun p hp => (hlec _).trans (hx.hcol p hp), fun p hp => by
          by_cases hep : row e = p
          · simp only [b', ite_eq_left hep]
            rw [hsum]
            have : insert e ((E.erase e).filter (row · = p)) = E.filter (row · = p) := by
              rw [← insert_erase he, filter_insert, ite_eq_left hep, erase_insert_eq_erase, erase_idem]
            rw [this]; push_cast; linarith [hx.hrow p hp]
          · simp only [b', ite_eq_right hep]
            exact (hle _).trans (hx.hrow p hp)⟩
    have heB : e ∉ B := fun h => by simpa using hB h
    refine ⟨insert e B, insert_subset he (hB.trans (erase_subset _ _)), ?_, ρ.indep_insert hre h2, fun p hp => ?_,
      fun q hq => ?_⟩
    · rw [card_insert_of_notMem heB]
      rw [ρ.contract_r, hre, insert_erase he] at h1
      push_cast; linarith
    · intro g hg g' hg' h h'
      rcases mem_insert.1 hg with rfl | hg
      · exact absurd h (hcole p hp)
      rcases mem_insert.1 hg' with rfl | hg'
      · exact absurd h' (hcole p hp)
      exact h3 p hp g hg g' hg' h h'
    · have := h4 q hq
      by_cases hep : row e = q
      · simp only [b', ite_eq_left hep] at this
        rw [filter_insert, ite_eq_left hep, card_insert_of_notMem fun h => heB (mem_filter.1 h).1]
        push_cast; linarith
      · simp only [b', ite_eq_right hep] at this
        rw [filter_insert, ite_eq_right hep]; exact this
  exact (no_extreme_gen hα0 hα1 hαa hlam hcomp hEne hx hext (fun e he h => h0 ⟨e, he, h⟩) (fun e he h => h1 ⟨e, he, h⟩) hC hRα hR).elim

end GenRound

/-- **Rounding with classes and weights.** -/
theorem rounding_gen {Z P Q C : Type*} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ρ : RankFn Z) (col : Z → P) (row : Z → Q) (cls : Z → C) (α : Q → ℝ) (a : Q → ℕ) (lam : ℝ) (hα0 : ∀ q, 0 < α q) (hα1 : ∀ q, α q ≤ 1)
    (hαa : ∀ q, α q < 1 → 1 < (1 - α q) * (a q + 1)) (hlam : lam < 1)
    (hcomp : ∀ g g', col g = col g' → cls g ≠ cls g' → lam + 1 ≤ α (row g) + α (row g')) (b : Q → ℕ) (x : Z → ℝ)
    (hx0 : ∀ e, 0 ≤ x e) (hxA : ∀ A : Finset Z, ∑ e ∈ A, x e ≤ ρ.r A) (hxZ : ∑ e, x e = ρ.r univ)
    (hcol : ∀ p, ∑ e ∈ univ.filter (col · = p), α (row e) * x e ≤ lam)
    (hrow : ∀ q, α q < 1 → ∑ e ∈ univ.filter (row · = q), x e ≤ b q) :
    ∃ B : Finset Z, (B.card : ℤ) = ρ.r univ ∧ ρ.Indep B ∧ (∀ g ∈ B, ∀ g' ∈ B, col g = col g' → cls g = cls g') ∧
      ∀ q, α q < 1 → (B.filter (row · = q)).card ≤ b q + a q := by
  classical
  obtain ⟨B, -, h1, h2, h3, h4⟩ := rounding_gen_aux (col := col) (row := row) (cls := cls) hα0 hα1 hαa hlam hcomp _ ρ univ univ
    (univ.filter fun q => α q < 1) (fun q => (b q : ℤ)) x rfl (fun q hq => (mem_filter.1 hq).2)
    ⟨hx0, fun e he => absurd (mem_univ e) he, hxA, hxZ, fun p _ => hcol p, fun q hq => by simpa using hrow q (mem_filter.1 hq).2⟩
  exact ⟨B, h1, h2, fun g hg g' hg' h => h3 _ (mem_univ _) g hg g' hg' h rfl,
    fun q hq => by exact_mod_cast h4 q (mem_filter.2 ⟨mem_univ _, hq⟩)⟩

end Lin
