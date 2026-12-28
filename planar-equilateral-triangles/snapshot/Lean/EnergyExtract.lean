import Progressions

/-! Extraction of a large small-difference set from cross energy.
The proof counts finite neighborhoods and paths. No probabilistic or
inverse theorem is assumed. -/

open Finset
open scoped Classical
noncomputable section
namespace Equi
namespace Extraction

private def near (U S : Finset ℂ) (x : ℂ) :=
  U.filter fun u => -(u+x) ∈ S

private def both (X S : Finset ℂ) (u v : ℂ) :=
  X.filter fun x => -(u+x) ∈ S ∧ -(v+x) ∈ S

private def bad (X S : Finset ℂ) (q : ℝ) (u : ℂ) (Y : Finset ℂ) :=
  Y.filter fun v => ((both X S u v).card : ℝ) < q

/-- Keep sums with at least aN representations. Their graph has at
least aN² edges, and there are at most N/a labels. -/
private theorem popular {U X : Finset ℂ} {a : ℝ} (ha : 0 < a)
    (sub : U ⊆ X) (hn : 0 < (X.card : ℝ))
    (rich : 2*a*(X.card : ℝ)^3 < (energy U X : ℝ)) :
    ∃ S : Finset ℂ, (S.card : ℝ) ≤ (1/a) * X.card ∧
      a*(X.card : ℝ)^2 ≤ ∑ x ∈ X, ((near U S x).card : ℝ) := by
  let P := U ×ˢ X
  let f := fun p : Pair => -(p.1 + p.2)
  let L := P.image f
  let m := fun z : ℂ => ((P.filter fun p => f p = z).card : ℝ)
  let N : ℝ := X.card
  let S := L.filter fun z => a*N ≤ m z
  have mass (T : Finset ℂ) : ∑ z ∈ T, m z = ((P.filter fun p => f p ∈ T).card : ℝ) := by
    unfold m
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  have total (T : Finset ℂ) : ∑ z ∈ T, m z ≤ N^2 := by
    rw [mass]
    have b : (P.filter fun p => f p ∈ T).card ≤ X.card^2 := by
      refine (card_filter_le _ _).trans ?_
      rw [show P = U ×ˢ X from rfl, card_product, pow_two]
      exact Nat.mul_le_mul_right _ (card_le_card sub)
    unfold N
    exact_mod_cast b
  have pos (z : ℂ) : 0 ≤ m z := Nat.cast_nonneg _
  have small (z : ℂ) : m z ≤ N := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p : Pair => p.2)
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).2
    · intro p hp p' hp' e
      have t := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      change -(p.1+p.2) = -(p'.1+p'.2) at t
      change p.2 = p'.2 at e
      rw [e] at t
      exact Prod.ext (add_right_cancel (neg_inj.mp t)) e
  refine ⟨S,?_,?_⟩
  · have b : ∑ _z ∈ S, a*N ≤ N^2 :=
      (sum_le_sum fun z hz => (mem_filter.mp hz).2).trans (total S)
    rw [sum_const,nsmul_eq_mul] at b
    change (S.card:ℝ) ≤ (1/a)*N
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
    simpa only [pow_two] using b
  · have sqsum : (energy U X : ℝ) = ∑ z ∈ L, (m z)^2 := by
      unfold energy m L P f
      rw [Nat.cast_sum]
      simp only [Nat.cast_pow]
    have h : ∑ z ∈ L, m z ^ 2 ≤
        ∑ z ∈ L, (a*N*m z + (if a*N ≤ m z then N*m z else 0)) := by
      apply sum_le_sum
      intro z _
      split
      · rw [pow_two]
        exact (mul_le_mul_of_nonneg_right (small z) (pos z)).trans
          (le_add_of_nonneg_left (mul_nonneg (mul_pos ha hn).le (pos z)))
      · rename_i h
        rw [add_zero, pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (pos z)
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum] at h
    rw [sqsum] at rich
    have d : a*N^2 ≤ ∑ z ∈ S, m z := by
      apply le_of_mul_le_mul_left _ hn
      change 2*a*N^3 < _ at rich
      change _ ≤ a*N*(∑ z ∈ L, m z) + N*(∑ z ∈ S, m z) at h
      linarith only [rich,h,mul_le_mul_of_nonneg_left (total L) (mul_pos ha hn).le]
    rw [mass] at d
    refine d.trans_eq ?_
    unfold near P f
    rw [card_filter, sum_product_right, Nat.cast_sum]
    simp only [card_filter]

private def badCount (X S : Finset ℂ) (q : ℝ) (Y : Finset ℂ) :=
  ∑ u ∈ Y, ((bad X S q u Y).card : ℝ)

/-- Count bad ordered pairs in all neighborhoods by their common neighbors. -/
private theorem few_bad (U X S : Finset ℂ) {q : ℝ} (hq : 0 ≤ q) (sub : U ⊆ X) :
    ∑ x ∈ X, badCount X S q (near U S x) ≤ q*(X.card : ℝ)^2 := by
  let D := (U ×ˢ U).filter fun p => ((both X S p.1 p.2).card : ℝ) < q
  have deb (x : ℂ) : badCount X S q (near U S x) =
      ((D.filter fun p => -(p.1+x) ∈ S ∧ -(p.2+x) ∈ S).card : ℝ) := by
    let Y := near U S x
    have eq : D.filter (fun p => -(p.1+x) ∈ S ∧ -(p.2+x) ∈ S) =
        (Y ×ˢ Y).filter (fun p => ((both X S p.1 p.2).card : ℝ) < q) := by
      ext p
      simp only [D,Y,near,mem_filter,mem_product]
      tauto
    rw [eq]
    unfold badCount bad
    rw [card_filter, sum_product, Nat.cast_sum]
    simp only [Y,card_filter]
  have swap : ∑ x ∈ X, badCount X S q (near U S x) =
      ∑ p ∈ D, ((both X S p.1 p.2).card : ℝ) := by
    simp only [deb, both, card_filter, Nat.cast_sum]
    rw [sum_comm]
  have sz : (D.card : ℝ) ≤ (X.card : ℝ)^2 := by
    have d : D.card ≤ X.card^2 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, pow_two]
      exact Nat.mul_le_mul (card_le_card sub) (card_le_card sub)
    exact_mod_cast d
  rw [swap]
  calc
    _ ≤ ∑ _p ∈ D, q := sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; gcongr

/-- Select a neighborhood of size at least aN/2 and bad pair density ≤ 1/16. -/
private theorem choose_near {U X S : Finset ℂ} {a q : ℝ} (ha : 0 < a)
    (sub : U ⊆ X) (hn : 0 < (X.card : ℝ))
    (edges : a*(X.card : ℝ)^2 ≤ ∑ x ∈ X, ((near U S x).card : ℝ))
    (eq : q = (a^2/64)*X.card) :
    ∃ Y : Finset ℂ, Y ⊆ U ∧ a*X.card/2 ≤ (Y.card:ℝ) ∧
      16 * badCount X S q Y ≤ (Y.card:ℝ)^2 := by
  let N : ℝ := X.card
  have hq : 0 ≤ q := by rw [eq]; positivity
  have low : ∑ _x ∈ X, ((a*N)^2/2) ≤
      ∑ x ∈ X, (a*N*(near U S x).card - 32 * badCount X S q (near U S x)) := by
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,← mul_sum,← mul_sum]
    have bads := few_bad U X S hq sub
    have eg := mul_le_mul_of_nonneg_left edges (mul_pos ha hn).le
    unfold N
    have step : 32 * (q*(X.card:ℝ)^2) =
        (a*(X.card:ℝ))^2*(X.card:ℝ)/2 := by rw [eq]; ring
    linarith only [bads,eg,step]
  obtain ⟨x,_,score⟩ := exists_le_of_sum_le
    (card_pos.mp (show 0 < X.card by exact_mod_cast hn)) low
  let Y := near U S x
  let M : ℝ := Y.card
  change (a*N)^2/2 ≤ a*N*M - 32 * badCount X S q Y at score
  have bp : 0 ≤ badCount X S q Y := by unfold badCount; positivity
  have large : a*N/2 ≤ M := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hn)
    linarith only [score,bp]
  refine ⟨Y,filter_subset _ _,large,?_⟩
  have most := mul_le_mul_of_nonneg_right large (show 0 ≤ M by unfold M; positivity)
  change 16 * badCount X S q Y ≤ M^2
  linarith only [score,most,sq_nonneg (a*N)]

/-- Remove vertices with too many bad partners. Every two remaining
vertices share at least half the neighborhood as good partners. -/
private theorem prune {X S Y : Finset ℂ} {q : ℝ} (hy : 0 < (Y.card:ℝ))
    (hb : 16 * badCount X S q Y ≤ (Y.card:ℝ)^2) :
    ∃ H : Finset ℂ, H ⊆ Y ∧ (Y.card:ℝ)/2 ≤ H.card ∧
      ∀ u ∈ H, ∀ w ∈ H, ∃ T : Finset ℂ, (Y.card:ℝ)/2 ≤ T.card ∧
        ∀ v ∈ T, q ≤ (both X S u v).card ∧ q ≤ (both X S w v).card := by
  let B := fun u => bad X S q u Y
  let D := Y.filter fun u => (Y.card:ℝ) < 4 * (B u).card
  have part : D ⊆ Y := filter_subset _ _
  have lost : (D.card:ℝ)*Y.card ≤ 4 * badCount X S q Y := by
    calc
      _ = ∑ _u ∈ D, (Y.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ u ∈ D, 4 * ((B u).card:ℝ) := sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ _ := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg part (by intros; positivity)
  have rem : (D.card:ℝ) ≤ (Y.card:ℝ)/2 := by
    apply le_of_mul_le_mul_right _ hy
    linarith only [lost,hb,sq_nonneg (Y.card:ℝ)]
  have good (u : ℂ) (hu : u ∈ Y \ D) : 4*((B u).card:ℝ) ≤ Y.card := by
    obtain ⟨h,m⟩ := mem_sdiff.mp hu
    exact le_of_not_gt (fun k => m (mem_filter.mpr ⟨h,k⟩))
  refine ⟨Y \ D,sdiff_subset,?_,?_⟩
  · have h : ((Y \ D).card:ℝ) + D.card = Y.card := by
      exact_mod_cast card_sdiff_add_card_eq_card part
    linarith
  · intro u hu w hw
    let E := B u ∪ B w
    have sub : E ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have sz : (E.card:ℝ) ≤ (B u).card + ((B w).card:ℝ) := by
      exact_mod_cast card_union_le (B u) (B w)
    have h : ((Y \ E).card:ℝ) + E.card = Y.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    refine ⟨Y \ E,by linarith only [good u hu,good w hw,sz,h],?_⟩
    intro v hv
    obtain ⟨hvY,hvE⟩ := mem_sdiff.mp hv
    exact ⟨le_of_not_gt fun t => hvE (mem_union_left _ (mem_filter.mpr ⟨hvY,t⟩)),
      le_of_not_gt fun t => hvE (mem_union_right _ (mem_filter.mpr ⟨hvY,t⟩))⟩

private abbrev Path := Sigma fun _ : ℂ => ℂ × ℂ
private abbrev Quad := (ℂ × ℂ) × (ℂ × ℂ)

private def record (u w : ℂ) (p : Path) : Quad :=
  ((-(u+p.2.1), -(p.1+p.2.1)), (-(w+p.2.2), -(p.1+p.2.2)))

private def value (z : Quad) := z.1.2 - z.1.1 + z.2.1 - z.2.2

private theorem record_inj (u w : ℂ) : Function.Injective (record u w) := by
  rintro ⟨c,v,z⟩ ⟨c',v',z'⟩ h
  simp only [record,Prod.mk.injEq,neg_inj,add_right_inj] at h
  obtain ⟨⟨rfl,hc⟩,rfl,_⟩ := h
  obtain rfl := add_right_cancel hc
  rfl

private def table (S : Finset ℂ) := (S ×ˢ S) ×ˢ (S ×ˢ S)

/-- For fixed endpoints, every choice of partner and two common neighbors
gives a different ordered quadruple of popular labels. -/
private theorem many_records {X S T : Finset ℂ} {q : ℝ} (hq : 0 ≤ q)
    {u w : ℂ} (good : ∀ v ∈ T, q ≤ (both X S u v).card ∧ q ≤ (both X S w v).card) :
    (T.card:ℝ)*q^2 ≤ (((table S).filter fun z => value z = u-w).card : ℝ) := by
  let F := fun v => (both X S u v) ×ˢ (both X S w v)
  have hit : (T.sigma F).card ≤ ((table S).filter fun z => value z = u-w).card := by
    apply card_le_card_of_injOn (record u w) _ (record_inj u w).injOn
    rintro ⟨v,y,z⟩ h
    obtain ⟨_,g⟩ := mem_sigma.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp g
    obtain ⟨_,hy⟩ := mem_filter.mp h₁
    obtain ⟨_,hz⟩ := mem_filter.mp h₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr hy,mem_product.mpr hz⟩,?_⟩
    simp only [record,value]
    ring
  refine le_trans ?_ (Nat.cast_le.mpr hit)
  rw [card_sigma,Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v hv
  unfold F
  rw [card_product, Nat.cast_mul, pow_two]
  exact mul_le_mul (good v hv).1 (good v hv).2 hq (Nat.cast_nonneg _)

/-- The label quadruples belonging to different differences are disjoint. -/
private theorem difference_bound {X S H Y : Finset ℂ} {q : ℝ} (hq : 0 ≤ q)
    (pairs : ∀ u ∈ H, ∀ w ∈ H, ∃ T : Finset ℂ, (Y.card:ℝ)/2 ≤ T.card ∧
      ∀ v ∈ T, q ≤ (both X S u v).card ∧ q ≤ (both X S w v).card) :
    ((differences H).card : ℝ) * ((Y.card:ℝ)/2 * q^2) ≤ (S.card:ℝ)^4 := by
  calc
    _ = ∑ _d ∈ differences H, ((Y.card:ℝ)/2 * q^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ differences H, (((table S).filter fun z => value z = d).card : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨⟨u,w⟩,mem,rfl⟩ := mem_image.mp hd
      obtain ⟨hu,hw⟩ := mem_product.mp mem
      obtain ⟨T,large,good⟩ := pairs u hu w hw
      exact (mul_le_mul_of_nonneg_right large (sq_nonneg q)).trans (many_records hq good)
    _ ≤ ((table S).card:ℝ) := by
      rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    _ = _ := by simp only [table,card_product,Nat.cast_mul]; ring

end Extraction

open Extraction

/-- A high-energy pair U ⊆ X contains a large subset of U with few
differences. Both constants depend only on the energy parameter. -/
theorem extraction : ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ U X : Finset ℂ, U ⊆ X → r^2 * (X.card:ℝ)^3 < (energy U X:ℝ) →
    ∃ H : Finset ℂ, H ⊆ U ∧ c * (X.card:ℝ) ≤ H.card ∧
      ((differences H).card:ℝ) ≤ C * (X.card:ℝ) := by
  intro r hr
  let a := r^2/2
  let b := a^2/64
  let c := a/4
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,(1/a)^4/(c*b^2),by positivity,?_⟩
  intro U X sub rich
  have hn : 0 < (X.card:ℝ) := by
    by_contra! h
    have z : (X.card:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have ze : X = ∅ := card_eq_zero.mp (by exact_mod_cast z)
    simp [ze,energy] at rich
  obtain ⟨S,small,edges⟩ := popular ha sub hn (by
    rw [show 2*a = r^2 by unfold a; ring]
    exact rich)
  let q := b * X.card
  have qp : 0 < q := mul_pos hb hn
  obtain ⟨Y,ys,yl,few⟩ := choose_near (q := q) ha sub hn edges rfl
  have yp : 0 < (Y.card:ℝ) := lt_of_lt_of_le (by positivity) yl
  obtain ⟨H,hs,hl,pairs⟩ := prune yp few
  have mid : c*X.card ≤ (Y.card:ℝ)/2 := by unfold c; linarith only [yl]
  refine ⟨H,hs.trans ys,mid.trans hl,?_⟩
  have count := difference_bound qp.le pairs
  apply le_of_mul_le_mul_right _ (show 0 < c*b^2*(X.card:ℝ)^3 by positivity)
  calc
    _ = ((differences H).card:ℝ) * (c*X.card * q^2) := by unfold q; ring
    _ ≤ ((differences H).card:ℝ) * ((Y.card:ℝ)/2 * q^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mid (sq_nonneg q))
        (Nat.cast_nonneg _)
    _ ≤ (S.card:ℝ)^4 := count
    _ ≤ ((1/a)*X.card)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) small 4
    _ = _ := by field_simp

end Equi
end

