import EnergyComplete
import Parallel
import TileBound

open Finset Filter
open scoped Classical
noncomputable section
namespace Equi
open ShortProjection

/-- An excess on a piece forces a line. No progression conclusion is needed. -/
def PieceLine : Prop :=
  ∀ K : ℕ, ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ A B C : Finset ℂ,
    let X := A ∪ B ∪ C
    (differences X).card ≤ K * X.card →
    comparison * (meanSize A B C)^2 + e * (X.card:ℝ)^2 < (triples A B C).card →
    ∃ L : Pair, L.1 ≠ 0 ∧ δ * X.card ≤ (Sq.cap X L : ℝ)

private lemma comparison_bounds : 0 ≤ comparison ∧ comparison ≤ 1 := by
  rw [capValue]
  refine ⟨by linarith [low],?_⟩
  unfold beta
  exact sub_le_self _ (by positivity)

private lemma absorb {e s η n m : ℝ} (η1 : 60 * η ≤ 1)
    (ηe : 180 * η ≤ e) (hn : 0 ≤ n) (hm : 0 ≤ m) (mn : m ≤ n)
    (hs : 0 ≤ s) (hsn : s ≤ 60 * η * n) :
    comparison * (m+s)^2 ≤ comparison * m^2 + e * n^2 := by
  have le := comparison_bounds.2
  have sn : s ≤ n := hsn.trans (mul_le_of_le_one_left hn η1)
  have h₁ : comparison * (2*m+s) ≤ 3*n := by
    exact (mul_le_of_le_one_left (by positivity) le).trans (by linarith)
  have h₂ : comparison * (2*m+s) * s ≤ (3*n) * (60 * η * n) :=
    mul_le_mul h₁ hsn hs (by positivity)
  linarith only [h₂, mul_le_mul_of_nonneg_right ηe (sq_nonneg n)]

private lemma estimate (input : TileComparison) {A B C : Finset ℂ}
    {u v : ℕ} {d : ℂ} (hd : d ≠ 0)
    (proj : ((A ∪ B ∪ C).image (transverse d)).card ≤ u)
    (sparse : ∀ L : Pair, L.1 ≠ 0 → Sq.cap (A ∪ B ∪ C) L ≤ v) :
    ((triples A B C).card:ℝ) ≤
      comparison * (meanSize A B C + 20*((u:ℝ)+v+1))^2 := by
  let X := A ∪ B ∪ C
  have h {Y : Finset ℂ} (sub : Y ⊆ X) {g : ℂ} (hg : g ≠ 0)
      (hx : (X.image (transverse g)).card ≤ u) : budget (Y.image (plane g)) u v := by
    refine ⟨(columns sub g).trans hx,?_⟩
    intro r
    obtain ⟨L,nz,w⟩ := rows hg sub r
    exact w.trans (sparse L nz)
  have a : A ⊆ X := subset_union_left.trans subset_union_left
  have b : B ⊆ X := subset_union_right.trans subset_union_left
  have c : C ⊆ X := subset_union_right
  have bd := tileBound input (h a hd proj) (h b hd proj)
    (h c (neg_ne_zero.mpr hd) ((neg_columns X d).trans proj))
  rw [card_image_of_injective _ (plane_inj hd),
    card_image_of_injective _ (plane_inj hd),
    card_image_of_injective _ (plane_inj (neg_ne_zero.mpr hd))] at bd
  exact (Nat.cast_le.mpr (convert_hits hd A B C)).trans bd

theorem pieceLine_of_tiles (input : TileComparison) : PieceLine := by
  intro K e he
  let η := min (1/60) (e/180)
  have pos : 0 < η := by unfold η; positivity
  have h₁ : 60 * η ≤ 1 := by linarith [show η ≤ 1/60 from min_le_left _ _]
  have h₂ : 180 * η ≤ e := by linarith [show η ≤ e/180 from min_le_right _ _]
  obtain ⟨t,ht⟩ := exists_nat_gt ((K:ℝ)^3 / η)
  have tp : 0 < (t:ℝ) := lt_of_le_of_lt (by positivity) ht
  let δ := min η (1/((cutoff K t:ℝ)+1))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ, dp, ?_⟩
  intro A B C X small rich
  by_contra! bad
  have np : X.Nonempty := by
    have posT : 0 < ((triples A B C).card:ℝ) :=
      lt_of_le_of_lt (add_nonneg (mul_nonneg comparison_bounds.1 (sq_nonneg _))
        (by positivity)) rich
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp posT)
    exact ⟨_,mem_union_right _ (mem_filter.mp hp).2⟩
  obtain ⟨z,hz⟩ := np
  obtain ⟨L,nz,hl⟩ := line one_ne_zero (transverse 1 z)
  have one : 1 < δ * X.card := by
    have cap : 0 < Sq.cap X L := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hl _ rfl⟩⟩
    exact lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ Sq.cap X L from cap)) (bad L nz)
  have big : cutoff K t < X.card := by
    have lim : δ * ((cutoff K t:ℝ)+1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have lt : (cutoff K t:ℝ)+1 < X.card := lt_of_mul_lt_mul_left (lim.trans_lt one) dp.le
    exact Nat.cast_lt.mp (by linarith : (cutoff K t:ℝ) < X.card)
  have dn : δ * X.card ≤ η * X.card :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  let w := ⌊η * X.card⌋₊
  have sparse : ∀ M : Pair, M.1 ≠ 0 → Sq.cap X M ≤ w :=
    fun M hn => Nat.le_floor ((bad M hn).le.trans dn)
  obtain ⟨d,hd,pr⟩ := projected small big
  have proj : (X.image (transverse d)).card ≤ w := by
    apply Nat.le_floor
    have h : ((X.image (transverse d)).card:ℝ)*t ≤ (K:ℝ)^3 * X.card := by exact_mod_cast pr
    have j := (div_lt_iff₀ pos).mp ht
    apply le_of_mul_le_mul_right _ tp
    linarith only [h,mul_le_mul_of_nonneg_right j.le (Nat.cast_nonneg X.card : (0:ℝ) ≤ _)]
  have mean : meanSize A B C ≤ X.card := by
    have b {S : Finset ℂ} (h : S ⊆ X) : (S.card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card h)
    unfold meanSize
    linarith [b (S:=A) (subset_union_left.trans subset_union_left),
      b (S:=B) (subset_union_right.trans subset_union_left), b (S:=C) subset_union_right]
  have est := estimate (A:=A) (B:=B) (C:=C) input hd proj sparse
  apply (not_lt_of_ge (est.trans (absorb h₁ h₂ (by positivity)
    (by unfold meanSize; positivity) mean (by positivity) ?_))) rich
  have bound : (w:ℝ) ≤ η * X.card := Nat.floor_le (by positivity)
  linarith only [bound,one,dn]

theorem caps_of_pieceLine (inv : PieceLine) :
    ShaoCaps := by
  have decomp := pieces_of_energy energyComplete
  intro e he
  have hp : 0 < e/2 := by positivity
  obtain ⟨K,hK⟩ := decomp (e/2) hp
  obtain ⟨d,hd,localBound⟩ := inv K (e/2) hp
  refine ⟨d*(e/2),mul_pos hd hp,?_⟩
  intro A B C _ ac bc rich
  obtain ⟨F,dis,info,loss⟩ := hK (A ∪ B ∪ C)
  have mean : meanSize A B C = C.card := by unfold meanSize; rw [ac,bc]; ring
  obtain ⟨H,hH,large,localRich⟩ :=
    rich_piece dis (fun H hH => (info H hH).1) hp loss (by
      rw [mean, show 2*(e/2) = e by ring]
      exact rich)
  obtain ⟨sub,bound⟩ := info H hH
  have eq : A ∩ H ∪ B ∩ H ∪ C ∩ H = H := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, inter_eq_right.mpr sub]
  have hit := localBound (A ∩ H) (B ∩ H) (C ∩ H)
    (by rw [eq]; exact bound) (by rw [eq]; exact localRich)
  rw [eq] at hit
  obtain ⟨L,nz,w⟩ := hit
  refine ⟨L,nz,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left large.le hd.le).trans
    (w.trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter (Sq.lies L) sub))))


theorem caps_of_tiles (h : TileComparison) : ShaoCaps :=
  caps_of_pieceLine (pieceLine_of_tiles h)

theorem equilateral_of_tiles (h : TileComparison) :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) :=
  Grid.limit_of_upper (caps_of_tiles h)

#print axioms pieceLine_of_tiles
#print axioms equilateral_of_tiles
end Equi
