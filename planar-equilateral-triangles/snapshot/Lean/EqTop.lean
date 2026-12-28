import EqCover
import EqSets
open Finset Complex Filter
open Sq (cap labels greedy Sparse sparse_scale)
noncomputable section
namespace Equi
open scoped Classical

def beta : ℝ := 1 - 3 * Real.sqrt 3 / (4*Real.pi)
lemma low : 1/2 < beta := by
  have rt : Real.sqrt 3 < 2 := by nlinarith [sq,Real.sqrt_nonneg 3]
  unfold beta
  rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

def triples (A B C : Finset ℂ) := (A ×ˢ B).filter (fun p => -(p.1+p.2) ∈ C)

lemma scale_count (P : Finset ℂ) : (counted P).card =
    (triples (P.image (u*·)) (P.image (v*·)) (P.image ((-1:ℂ)*·))).card := by
  apply card_bij (fun p _ => (u*p.1,v*p.2))
  · intro p hp
    obtain ⟨a,c,b⟩ := mem.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ c⟩,
        mem_image.mpr ⟨_,b,by simp [rot,mid]⟩⟩
  · intro p _ q _ he
    exact Prod.ext (mul_left_cancel₀ une (congrArg Prod.fst he))
      (mul_left_cancel₀ vne (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hb⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,he⟩ := mem_image.mp hb
    simp only [neg_one_mul,neg_inj] at he
    subst b
    exact ⟨(a,c),mem.mpr ⟨ha,hc,hb⟩,rfl⟩

-- Precisely the equal-size, rank-one line consequence of Shao 2.1,
-- with the evaluated disk comparison, for positive set sizes.
def ShaoLine : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A B C : Finset ℂ,
    0 < A.card → A.card = C.card → B.card = C.card →
    beta * C.card^2 + e * (↑(A ∪ B ∪ C).card:ℝ)^2 < (triples A B C).card →
    ∃ L : Pair, L.1 ≠ 0 ∧ d * (A ∪ B ∪ C).card ≤ (cap (A ∪ B ∪ C) L : ℝ)

lemma sparse (input : ShaoLine) (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (P : Finset ℂ), P.card ≤ n → Sparse P (d*n) →
    ((counted P).card:ℝ) ≤ beta * P.card^2 + e*n^2 := by
  obtain ⟨d,hd,h⟩ := input (e/9) (by positivity)
  refine ⟨d*e/3,by positivity,?_⟩
  intro n P pn hs
  by_contra! bad
  have hp : (P.card:ℝ) ≤ n := by exact_mod_cast pn
  have top : ((counted P).card:ℝ) ≤ (P.card:ℝ)^2 := by
    have card := card_le_card (show counted P ⊆ P ×ˢ P from filter_subset _ _)
    rw [card_product,← pow_two] at card
    exact_mod_cast card
  have m : e*(n:ℝ)^2 < (P.card:ℝ)^2 := by nlinarith [low,sq_nonneg (P.card:ℝ)]
  have pp : 0 < (P.card:ℝ) := by
    by_contra! np
    nlinarith [Nat.cast_nonneg (α:=ℝ) P.card,show 0 ≤ e*(n:ℝ)^2 by positivity]
  have small : e*n < (P.card:ℝ) := by
    by_contra! big
    nlinarith [mul_le_mul_of_nonneg_right big (show (0:ℝ) ≤ n by positivity)]
  let A := P.image (u*·)
  let B := P.image (v*·)
  let C := P.image ((-1:ℂ)*·)
  let S := A ∪ B ∪ C
  have aa : A.card = P.card := card_image_of_injective _ (mul_right_injective₀ une)
  have bb : B.card = P.card := card_image_of_injective _ (mul_right_injective₀ vne)
  have cc : C.card = P.card := card_image_of_injective _ (mul_right_injective₀ (by norm_num))
  have hi : (S.card:ℝ) ≤ 3*n := by
    have z : S.card ≤ 3*n := by
      unfold S
      have t := card_union_le A B
      have y := card_union_le (A ∪ B) C
      omega
    exact_mod_cast z
  have lo : (P.card:ℝ) ≤ S.card := by
    have z : P.card ≤ S.card := cc ▸ card_le_card (show C ⊆ S from subset_union_right)
    exact_mod_cast z
  rw [scale_count] at bad
  have b : beta * C.card^2 + (e/9)*(S.card:ℝ)^2 < (triples A B C).card := by
    rw [cc]
    refine lt_of_le_of_lt ?_ bad
    have t : (S.card:ℝ)^2 ≤ (3*n:ℝ)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left t he.le]
  obtain ⟨M,hn,hh⟩ := h A B C (by rw [aa]; exact_mod_cast pp)
    (aa.trans cc.symm) (bb.trans cc.symm) b
  have a1 := sparse_scale hs une M hn
  have a2 := sparse_scale hs vne M hn
  have a3 := sparse_scale hs (show (-1:ℂ) ≠ 0 by norm_num) M hn
  have capu (X Y : Finset ℂ) : (cap (X ∪ Y) M:ℝ) ≤ (cap X M:ℝ) + cap Y M := by
    unfold Sq.cap
    rw [filter_union]
    exact_mod_cast card_union_le _ _
  have st : d * (e*n) < d*S.card := mul_lt_mul_of_pos_left (small.trans_le lo) hd
  unfold S A B C at *
  linarith [capu (P.image (u*·)) (P.image (v*·)),
    capu (P.image (u*·) ∪ P.image (v*·)) (P.image ((-1:ℂ)*·))]

theorem combine {P V : Finset ℂ} {L : Finset Pair} {f : ℂ → Pair}
    (sub : V ⊆ P) (hf : labels P V L f) {l : ℕ}
    (hc : ∀ M : Pair, M.1 ≠ 0 → cap V M ≤ l) :
    ((counted P).card:ℝ) ≤ (counted V).card +
      (((P.card:ℝ)-V.card)^2/2 + (L.card:ℝ)^2*P.card) + 3*L.card*l*P.card := by
  have a : ((counted P).card:ℝ) ≤ (counted V).card + ((inside P V).card:ℝ) +
      3*(crossing P V).card := by exact_mod_cast divide P V
  have b : 2*((inside P V).card:ℝ) ≤ ((P \ V).card:ℝ)^2 +
      2*((L.card:ℝ)^2*P.card) := by exact_mod_cast inside_le hf
  have c : ((crossing P V).card:ℝ) ≤ (L.card:ℝ)*P.card*l := by
    exact_mod_cast crossing_le hf hc
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at b
  linarith

theorem upper (input : ShaoLine) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((counted P).card:ℝ) ≤ (beta + e) * P.card^2 := by
  obtain ⟨d,hd,hN⟩ := sparse input (e/3) (by positivity)
  let t := min d (e/9)
  obtain ⟨K,hK⟩ := greedy t (lt_min hd (by positivity))
  obtain ⟨M,hM⟩ := exists_nat_gt ((K:ℝ)^2/(e/3))
  refine ⟨M+1,?_⟩
  intro P hn
  obtain ⟨V,L,f,l,sub,lk,lab,capL,small⟩ := hK P (by omega)
  have v0 : V.card ≤ P.card := card_le_card sub
  have v1 : (V.card:ℝ) ≤ P.card := by exact_mod_cast v0
  have dl : (l:ℝ) ≤ d*P.card := by
    have ht : t ≤ d := min_le_left .. 
    nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) L.card) (Nat.cast_nonneg (α:=ℝ) l)]
  have hV : Sparse V (d*P.card) := by
    intro B hB
    exact le_trans (by exact_mod_cast capL B hB) dl
  have sc := hN P.card V v0 hV
  have g1 : (L.card:ℝ)^2 ≤ (e/3)*P.card := by
    have g : (K:ℝ)^2 < (M:ℝ)*(e/3) := (div_lt_iff₀ (by positivity)).mp hM
    rw [mul_comm]
    exact le_trans (by gcongr) (le_trans g.le (by gcongr; omega))
  have g2 : 3*(L.card:ℝ)*l ≤ (e/3)*P.card := by
    have ht : t ≤ e/9 := min_le_right .. 
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card),
      Nat.cast_nonneg (α:=ℝ) l]
  have g3 : ((P.card:ℝ)-V.card)^2/2 ≤ beta * ((P.card:ℝ)^2 - (V.card:ℝ)^2) := by
    have hh : ((P.card:ℝ)-V.card)^2 ≤ ((P.card:ℝ)^2 - (V.card:ℝ)^2) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) V.card]
    nlinarith [mul_le_mul_of_nonneg_right low.le
      (show (0:ℝ) ≤ (P.card:ℝ)^2-(V.card:ℝ)^2 by nlinarith [sq_nonneg ((P.card:ℝ)-V.card)])]
  have hp := Nat.cast_nonneg (α:=ℝ) P.card
  linarith [combine sub lab capL,mul_le_mul_of_nonneg_right g1 hp,
    mul_le_mul_of_nonneg_right g2 hp]
end Equi
