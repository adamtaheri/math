import Lin.Inter

/-! # Iterative rounding: a base with exact column bounds and row bounds violated by at most `3` -/

open Finset

namespace Lin

section Atoms
variable {Z : Type*} [DecidableEq Z]

/-- The atoms of a ring of sets on which a positive weight is integral: they are at most `x(E)` many, and a
vector that vanishes on every atom vanishes on every member of the ring. -/
theorem exists_atoms (P : Finset Z → Prop) (E : Finset Z) (x : Z → ℝ) (h0 : P ∅) (hE : P E)
    (hi : ∀ A B, P A → P B → P (A ∩ B)) (hu : ∀ A B, P A → P B → P (A ∪ B))
    (hx : ∀ e ∈ E, 0 < x e) (hint : ∀ A, P A → ∃ n : ℤ, ∑ e ∈ A, x e = n) :
    ∃ D : Finset (Finset Z), (D.card : ℝ) ≤ ∑ e ∈ E, x e ∧
      ∀ y : Z → ℝ, (∀ d ∈ D, ∑ e ∈ d, y e = 0) → ∀ A ⊆ E, P A → ∑ e ∈ A, y e = 0 := by
  classical
  have hI : ∀ F : Finset (Finset Z), (∀ A ∈ F, P A) → P (E.filter fun f => ∀ A ∈ F, f ∈ A) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hE
    | insert A F _ ih =>
      intro h
      have h1 := hi _ _ (h A (mem_insert_self _ _)) (ih fun B hB => h B (mem_insert_of_mem hB))
      convert h1 using 1
      ext f; simp only [mem_filter, mem_insert, forall_eq_or_imp, mem_inter]; tauto
  have hU : ∀ (F : Finset Z) (T : Z → Finset Z), (∀ e ∈ F, P (T e)) → P (F.biUnion T) := by
    intro F T
    induction F using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a F _ ih =>
      intro h
      rw [biUnion_insert]
      exact hu _ _ (h a (mem_insert_self _ _)) (ih fun B hB => h B (mem_insert_of_mem hB))
  let T : Z → Finset Z := fun e => E.filter fun f => ∀ A ∈ E.powerset.filter (fun A => P A ∧ e ∈ A), f ∈ A
  have hTP : ∀ e, P (T e) := fun e => hI _ fun A hA => (mem_filter.1 hA).2.1
  have hTE : ∀ e, T e ⊆ E := fun e => filter_subset _ _
  have hTs : ∀ e ∈ E, e ∈ T e := fun e he => mem_filter.2 ⟨he, fun A hA => (mem_filter.1 hA).2.2⟩
  have hTm : ∀ e, ∀ A ⊆ E, P A → e ∈ A → T e ⊆ A := fun e A hA hPA he f hf =>
    (mem_filter.1 hf).2 A (mem_filter.2 ⟨mem_powerset.2 hA, hPA, he⟩)
  refine ⟨(E.image T).image (fun t => E.filter (T · = t)), ?_, ?_⟩
  · have h1 : (((E.image T).image (fun t => E.filter (T · = t))).card : ℝ) ≤ (E.image T).card := by
      exact_mod_cast card_image_le
    refine h1.trans ?_
    rw [← sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem T he) x, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 ht
    have hpos : 0 < ∑ f ∈ E.filter (T · = T e), x f :=
      sum_pos (fun f hf => hx f (mem_filter.1 hf).1) ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    have hsub : E.filter (T · = T e) ⊆ T e := by
      intro f hf
      obtain ⟨hf, hf'⟩ := mem_filter.1 hf
      rw [← hf']; exact hTs f hf
    have hrest : T e \ E.filter (T · = T e) = (T e \ E.filter (T · = T e)).biUnion T := by
      ext g
      simp only [mem_biUnion]
      constructor
      · intro hg
        exact ⟨g, hg, hTs g (hTE e (mem_sdiff.1 hg).1)⟩
      · rintro ⟨f, hf, hg⟩
        obtain ⟨hf, hf'⟩ := mem_sdiff.1 hf
        have hfe : T f ⊆ T e := hTm f _ (hTE e) (hTP e) hf
        refine mem_sdiff.2 ⟨hfe hg, fun hg' => hf' (mem_filter.2 ⟨hTE e hf, ?_⟩)⟩
        have : T g ⊆ T f := hTm g _ (hTE f) (hTP f) hg
        rw [(mem_filter.1 hg').2] at this
        exact hfe.antisymm this
    obtain ⟨n1, h1⟩ := hint _ (hTP e)
    obtain ⟨n2, h2⟩ := hint _ (hU (T e \ E.filter (T · = T e)) T fun f _ => hTP f)
    rw [← hrest] at h2
    have h3 := sum_sdiff (f := x) hsub
    rw [h1, h2] at h3
    have h4 : ∑ f ∈ E.filter (T · = T e), x f = ((n1 - n2 : ℤ) : ℝ) := by push_cast; linarith
    rw [h4] at hpos ⊢
    have : 0 < n1 - n2 := by exact_mod_cast hpos
    have : (1 : ℤ) ≤ n1 - n2 := this
    exact_mod_cast this
  · intro y hy A hA hPA
    rw [← sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem T he) y]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 ht
    have : A.filter (T · = T e) = E.filter (T · = T e) := by
      ext f
      simp only [mem_filter]
      refine ⟨fun h => ⟨hA h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      have := hTs f h.1
      rw [h.2] at this
      exact hTm e A hA hPA he this
    rw [this]
    exact hy _ (mem_image_of_mem _ (mem_image_of_mem _ (hA he)))

/-- Fewer than `|E|` homogeneous sum conditions have a nonzero solution supported on `E`. -/
theorem exists_kernel (E : Finset Z) (F : Finset (Finset Z)) (h : F.card < E.card) :
    ∃ y : Z → ℝ, y ≠ 0 ∧ (∀ e ∉ E, y e = 0) ∧ ∀ S ∈ F, ∑ e ∈ S, y e = 0 := by
  classical
  let ext0 : (E → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun v e => if h : e ∈ E then v ⟨e, h⟩ else 0
      map_add' := fun v w => by ext e; by_cases h : e ∈ E <;> simp [h]
      map_smul' := fun c v => by ext e; by_cases h : e ∈ E <;> simp [h] }
  let L : (E → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun v S => ∑ e ∈ S.1, ext0 v e
      map_add' := fun v w => by ext S; simp [sum_add_distrib]
      map_smul' := fun c v => by ext S; simp [mul_sum] }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨ext0 v, fun h0 => hv0 ?_, fun e he => ?_, fun S hS => ?_⟩
  · ext e
    have := congrFun h0 e.1
    simpa [ext0] using this
  · simp [ext0, he]
  · exact congrFun (LinearMap.mem_ker.1 hv) ⟨S, hS⟩

end Atoms

section Round
variable {Z P Q : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq P] [DecidableEq Q]

/-- The points of the current polytope. -/
structure Feas (col : Z → P) (row : Z → Q) (ε : ℝ) (ρ : RankFn Z) (E : Finset Z) (CC : Finset P)
    (RR : Finset Q) (b : Q → ℤ) (x : Z → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  supp : ∀ e ∉ E, x e = 0
  ind : ∀ A : Finset Z, ∑ e ∈ A, x e ≤ ρ.r A
  tot : ∑ e ∈ E, x e = ρ.r E
  hcol : ∀ p ∈ CC, ∑ e ∈ E.filter (col · = p), x e ≤ ε
  hrow : ∀ q ∈ RR, ∑ e ∈ E.filter (row · = q), x e ≤ b q

variable {col : Z → P} {row : Z → Q} {ε : ℝ} {ρ : RankFn Z} {E : Finset Z} {CC : Finset P}
    {RR : Finset Q} {b : Q → ℤ} {x : Z → ℝ}

omit [Fintype Z] in
theorem Feas.le_one (h : Feas col row ε ρ E CC RR b x) (e : Z) : x e ≤ 1 := by
  have h1 := h.ind {e}
  rw [sum_singleton] at h1
  have : (ρ.r {e} : ℝ) ≤ 1 := by exact_mod_cast ρ.single e
  linarith

omit [Fintype Z] in
theorem isClosed_feas : IsClosed {x : Z → ℝ | Feas col row ε ρ E CC RR b x} := by
  have : {x : Z → ℝ | Feas col row ε ρ E CC RR b x} =
      {x | ∀ e, 0 ≤ x e} ∩ {x | ∀ e, e ∉ E → x e = 0} ∩ {x | ∀ A : Finset Z, ∑ e ∈ A, x e ≤ (ρ.r A : ℝ)} ∩
      {x | ∑ e ∈ E, x e = (ρ.r E : ℝ)} ∩ {x | ∀ p, p ∈ CC → ∑ e ∈ E.filter (col · = p), x e ≤ ε} ∩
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
theorem isCompact_feas : IsCompact {x : Z → ℝ | Feas col row ε ρ E CC RR b x} :=
  (isCompact_Icc (a := (0 : Z → ℝ)) (b := 1)).of_isClosed_subset isClosed_feas
    fun _ hx => ⟨hx.nonneg, hx.le_one⟩

open Filter Topology in
theorem ev_le {a c d : ℝ} (h : a ≤ c) (h' : a = c → d = 0) : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * d ≤ c := by
  rcases h.lt_or_eq with h | h
  · have : Tendsto (fun t : ℝ => a + t * d) (𝓝 0) (𝓝 (a + 0 * d)) := by
      apply Continuous.tendsto; fun_prop
    rw [zero_mul, add_zero] at this
    exact (this.eventually (gt_mem_nhds h)).mono fun _ => le_of_lt
  · rw [h' h]; simp [h]

/-- The extreme point argument: if no variable is `0` or `1` some constraint can be dropped. -/
theorem no_extreme (hε : ε < 2 / 3) (hEne : E.Nonempty) (h : Feas col row ε ρ E CC RR b x)
    (hext : x ∈ Set.extremePoints ℝ {x : Z → ℝ | Feas col row ε ρ E CC RR b x})
    (h0 : ∀ e ∈ E, x e ≠ 0) (h1 : ∀ e ∈ E, x e ≠ 1)
    (hC : ∀ p ∈ CC, 2 ≤ (E.filter (col · = p)).card)
    (hR : ∀ q ∈ RR, b q + 4 ≤ ((E.filter (row · = q)).card : ℤ)) : False := by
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
  let Ct := CC.filter fun p => ∑ e ∈ E.filter (col · = p), x e = ε
  let Rt := RR.filter fun q => ∑ e ∈ E.filter (row · = q), x e = b q
  let F := D ∪ Ct.image (fun p => E.filter (col · = p)) ∪ Rt.image (fun q => E.filter (row · = q))
  have hFc : F.card ≤ D.card + Ct.card + Rt.card :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add le_rfl card_image_le)) card_image_le)
  -- the token count
  have hs : ∑ e ∈ E, (1 - x e) = E.card - ∑ e ∈ E, x e := by simp [sum_sub_distrib]
  have hs0 : 0 < ∑ e ∈ E, (1 - x e) := sum_pos (fun e he => by linarith [hlt e he]) hEne
  have hc : (Ct.card : ℝ) * (2 - ε) ≤ ∑ e ∈ E, (1 - x e) := by
    calc (Ct.card : ℝ) * (2 - ε) = ∑ p ∈ Ct, (2 - ε) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Ct, ∑ e ∈ E.filter (col · = p), (1 - x e) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp, hp'⟩ := mem_filter.1 hp
        have : (2 : ℝ) ≤ (E.filter (col · = p)).card := by exact_mod_cast hC p hp
        rw [sum_sub_distrib, hp']; simp only [sum_const, nsmul_eq_mul, mul_one]; linarith
      _ ≤ ∑ e ∈ E, (1 - x e) := by
        exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun p _ =>
          sum_nonneg fun e _ => by linarith [h.le_one e]
  have hr : (Rt.card : ℝ) * 4 ≤ ∑ e ∈ E, (1 - x e) := by
    calc (Rt.card : ℝ) * 4 = ∑ p ∈ Rt, (4 : ℝ) := by simp
      _ ≤ ∑ q ∈ Rt, ∑ e ∈ E.filter (row · = q), (1 - x e) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp, hp'⟩ := mem_filter.1 hp
        have : (b p : ℝ) + 4 ≤ (E.filter (row · = p)).card := by exact_mod_cast hR p hp
        rw [sum_sub_distrib, hp']; simp only [sum_const, nsmul_eq_mul, mul_one]; linarith
      _ ≤ ∑ e ∈ E, (1 - x e) := by
        exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun p _ =>
          sum_nonneg fun e _ => by linarith [h.le_one e]
  have hcard : F.card < E.card := by
    have hF' : (F.card : ℝ) ≤ D.card + Ct.card + Rt.card := by exact_mod_cast hFc
    have : (F.card : ℝ) < E.card := by
      rcases Nat.eq_zero_or_pos Ct.card with hc0 | hc0
      · rw [hc0] at hF'; push_cast at hF'; linarith
      · have hc1 : (0 : ℝ) < Ct.card := by exact_mod_cast hc0
        have := mul_pos hc1 (sub_pos.2 hε)
        linarith
    exact_mod_cast this
  obtain ⟨y, hy0, hyE, hyF⟩ := exists_kernel E F hcard
  have hyD := hDy y fun d hd => hyF d (mem_union_left _ (mem_union_left _ hd))
  have key : ∀ᶠ t in nhds (0 : ℝ), Feas col row ε ρ E CC RR b (fun e => x e + t * y e) := by
    have k1 : ∀ᶠ t in nhds (0 : ℝ), ∀ e, -x e + t * (-y e) ≤ 0 :=
      Filter.eventually_all.2 fun e => ev_le (by linarith [h.nonneg e]) fun hh => by
        rw [hyE e fun he => h0 e he (by linarith)]; simp
    have k2 : ∀ᶠ t in nhds (0 : ℝ), ∀ A : Finset Z, ∑ e ∈ A, x e + t * ∑ e ∈ A, y e ≤ ρ.r A := by
      refine Filter.eventually_all.2 fun A => ev_le (h.ind A) fun hA => ?_
      have hs : ∀ z : Z → ℝ, (∀ e ∉ E, z e = 0) → ∑ e ∈ A, z e = ∑ e ∈ A ∩ E, z e := fun z hz =>
        (sum_subset inter_subset_left fun e he he' => hz e fun hE => he' (mem_inter.2 ⟨he, hE⟩)).symm
      rw [hs y hyE]
      exact hyD _ inter_subset_right (hmod A E hA h.tot).1
    have k3 : ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ CC, ∑ e ∈ E.filter (col · = p), x e +
        t * ∑ e ∈ E.filter (col · = p), y e ≤ ε := by
      refine (Filter.eventually_all_finset CC).2 fun p hp => ev_le (h.hcol p hp) fun hh => ?_
      exact hyF _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨hp, hh⟩, rfl⟩)))
    have k4 : ∀ᶠ t in nhds (0 : ℝ), ∀ q ∈ RR, ∑ e ∈ E.filter (row · = q), x e +
        t * ∑ e ∈ E.filter (row · = q), y e ≤ b q := by
      refine (Filter.eventually_all_finset RR).2 fun p hp => ev_le (h.hrow p hp) fun hh => ?_
      exact hyF _ (mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨hp, hh⟩, rfl⟩))
    filter_upwards [k1, k2, k3, k4] with t k1 k2 k3 k4
    refine ⟨fun e => by linarith [k1 e], fun e he => by simp [h.supp e he, hyE e he], fun A => ?_, ?_,
      fun p hp => ?_, fun q hq => ?_⟩
    · rw [sum_add_distrib, ← mul_sum]; exact k2 A
    · rw [sum_add_distrib, ← mul_sum, hyD E subset_rfl h.tot, h.tot]; simp
    · rw [sum_add_distrib, ← mul_sum]; exact k3 p hp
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

theorem rounding_aux (hε : ε < 2 / 3) (n : ℕ) : ∀ (ρ : RankFn Z) (E : Finset Z) (CC : Finset P) (RR : Finset Q)
    (b : Q → ℤ) (x : Z → ℝ), E.card + CC.card + RR.card = n → Feas col row ε ρ E CC RR b x →
    ∃ B ⊆ E, (B.card : ℤ) = ρ.r E ∧ ρ.Indep B ∧ (∀ p ∈ CC, (B.filter (col · = p)).card ≤ 1) ∧
      ∀ q ∈ RR, ((B.filter (row · = q)).card : ℤ) ≤ b q + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ E CC RR b x₀ hn hx₀
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · refine ⟨∅, subset_rfl, by simp [ρ.empty], ρ.indep_empty, by simp, fun q hq => ?_⟩
    have := hx₀.hrow q hq
    simp only [filter_empty, sum_empty] at this
    have : 0 ≤ b q := by exact_mod_cast this
    simp; omega
  by_cases hC : ∀ p ∈ CC, 2 ≤ (E.filter (col · = p)).card
  swap
  · push Not at hC
    obtain ⟨p, hp, hpc⟩ := hC
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem hp; omega) ρ E (CC.erase p) RR b x₀ rfl
      ⟨hx₀.nonneg, hx₀.supp, hx₀.ind, hx₀.tot, fun q hq => hx₀.hcol q (mem_of_mem_erase hq), hx₀.hrow⟩
    refine ⟨B, hB, h1, h2, fun q hq => ?_, h4⟩
    by_cases hqp : q = p
    · subst hqp
      have := card_le_card (filter_subset_filter (col · = q) hB)
      omega
    · exact h3 q (mem_erase.2 ⟨hqp, hq⟩)
  by_cases hR : ∀ q ∈ RR, b q + 4 ≤ ((E.filter (row · = q)).card : ℤ)
  swap
  · push Not at hR
    obtain ⟨p, hp, hpc⟩ := hR
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem hp; omega) ρ E CC (RR.erase p) b x₀ rfl
      ⟨hx₀.nonneg, hx₀.supp, hx₀.ind, hx₀.tot, hx₀.hcol, fun q hq => hx₀.hrow q (mem_of_mem_erase hq)⟩
    refine ⟨B, hB, h1, h2, h3, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have := card_le_card (filter_subset_filter (row · = q) hB)
      omega
    · exact h4 q (mem_erase.2 ⟨hqp, hq⟩)
  obtain ⟨x, hext⟩ := (isCompact_feas (col := col) (row := row) (ε := ε) (ρ := ρ) (E := E) (CC := CC) (RR := RR)
    (b := b)).extremePoints_nonempty ⟨x₀, hx₀⟩
  have hx : Feas col row ε ρ E CC RR b x := hext.1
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
    obtain ⟨B, hB, h1, h2⟩ := ih _ (by have := card_erase_lt_of_mem he; omega) ρ (E.erase e) CC RR b x rfl
      ⟨hx.nonneg, fun f hf => by
        by_cases hfe : f = e
        · rw [hfe, hxe]
        · exact hx.supp f fun h => hf (mem_erase.2 ⟨hfe, h⟩), hx.ind, by rw [hsum, hr, hx.tot],
        fun p hp => (hle _).trans (hx.hcol p hp), fun p hp => (hle _).trans (hx.hrow p hp)⟩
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
    have hcole : ∀ p ∈ CC, col e ≠ p := by
      intro p hp hpe
      have a1 := hx.hcol p hp
      have a2 := single_le_sum (f := x) (fun f _ => hx.nonneg f) (mem_filter.2 ⟨he, hpe⟩ : e ∈ E.filter (col · = p))
      linarith
    let b' : Q → ℤ := fun q => if row e = q then b q - 1 else b q
    obtain ⟨B, hB, h1, h2, h3, h4⟩ := ih _ (by have := card_erase_lt_of_mem he; omega) (ρ.contract e) (E.erase e) CC RR
      b' x' rfl ⟨hx'0, fun f hf => by
        by_cases hfe : f = e
        · rw [hfe, hx'e]
        · rw [hx'n f hfe]; exact hx.supp f fun h => hf (mem_erase.2 ⟨hfe, h⟩),
        fun A => by
          rw [hsum, ρ.contract_r, hre]; push_cast; linarith [hx.ind (insert e A)],
        by rw [hsum, ρ.contract_r, hre, insert_erase he, hx.tot]; push_cast; ring,
        fun p hp => (hle _).trans (hx.hcol p hp), fun p hp => by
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
    · rw [filter_insert, ite_eq_right (hcole p hp)]; exact h3 p hp
    · have := h4 q hq
      by_cases hep : row e = q
      · simp only [b', ite_eq_left hep] at this
        rw [filter_insert, ite_eq_left hep, card_insert_of_notMem fun h => heB (mem_filter.1 h).1]
        push_cast; linarith
      · simp only [b', ite_eq_right hep] at this
        rw [filter_insert, ite_eq_right hep]; exact this
  exact (no_extreme hε hEne hx hext (fun e he h => h0 ⟨e, he, h⟩) (fun e he h => h1 ⟨e, he, h⟩) hC hR).elim

end Round

theorem rounding {Z P Q : Type*} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ρ : RankFn Z) (col : Z → P) (row : Z → Q) (ε : ℝ) (hε : ε < 2 / 3) (b : Q → ℕ) (x : Z → ℝ)
    (hx0 : ∀ e, 0 ≤ x e) (hxA : ∀ A : Finset Z, ∑ e ∈ A, x e ≤ ρ.r A) (hxZ : ∑ e, x e = ρ.r univ)
    (hcol : ∀ p, ∑ e ∈ univ.filter (col · = p), x e ≤ ε)
    (hrow : ∀ q, ∑ e ∈ univ.filter (row · = q), x e ≤ b q) :
    ∃ B : Finset Z, (B.card : ℤ) = ρ.r univ ∧ ρ.Indep B ∧ (∀ p, (B.filter (col · = p)).card ≤ 1) ∧
      ∀ q, (B.filter (row · = q)).card ≤ b q + 3 := by
  obtain ⟨B, -, h1, h2, h3, h4⟩ := rounding_aux (col := col) (row := row) hε _ ρ univ univ univ (fun q => (b q : ℤ)) x rfl
    ⟨hx0, fun e he => absurd (mem_univ e) he, hxA, hxZ, fun p _ => hcol p, fun q _ => by simpa using hrow q⟩
  exact ⟨B, h1, h2, fun p => h3 p (mem_univ p), fun q => by exact_mod_cast h4 q (mem_univ q)⟩

end Lin
