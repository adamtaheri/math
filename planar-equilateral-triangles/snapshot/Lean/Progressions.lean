import EqDisk

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Equi

/-- A finite arithmetic progression in the plane. The case h = 0 includes
rank zero, and m denotes the last index. -/
def progression (a h : ℂ) (m : ℕ) : Finset ℂ :=
  (range (m+1)).image fun j : ℕ => a + (j:ℂ)*h

/-- The equal-cardinality, k = 3 and d = 1 consequence of Shao's Theorem 2.1.
The comparison is the normalized disk integral from EqDisk. Only the number
of captured points is used. No upper bound on progression length is required. -/
def ShaoProgressions : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A B C : Finset ℂ,
    0 < A.card → A.card = C.card → B.card = C.card →
    comparison * C.card^2 + e * (↑(A ∪ B ∪ C).card:ℝ)^2 < (triples A B C).card →
    ∃ (a h : ℂ) (m : ℕ),
      d * (A ∪ B ∪ C).card ≤ (((A ∪ B ∪ C) ∩ progression a h m).card : ℝ)

/-- The phase of an ordinary real line containing a progression is h/conj h.
A zero step needs only the horizontal line through the initial point. -/
theorem progression_line (a h : ℂ) (m : ℕ) :
    ∃ L : Pair, L.1 ≠ 0 ∧ ∀ z ∈ progression a h m, Sq.lies L z := by
  have phase : ∃ p : ℂ, p ≠ 0 ∧ p * conj h = h := by
    by_cases zero : h = 0
    · exact ⟨1,one_ne_zero,by simp [zero]⟩
    have nc : conj h ≠ 0 := (map_ne_zero _).mpr zero
    exact ⟨h / conj h, div_ne_zero zero nc, div_mul_cancel₀ _ nc⟩
  obtain ⟨p,nz,step⟩ := phase
  refine ⟨(p, a - p * conj a), nz, ?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  simp only [Sq.lies, map_add, map_mul, map_natCast]
  linear_combination -(j:ℂ)*step

theorem caps_of_progressions (p : ShaoProgressions) : ShaoCaps := by
  intro e he
  obtain ⟨d,hd,h⟩ := p e he
  refine ⟨d,hd,?_⟩
  intro A B C ha ac bc rich
  obtain ⟨a,g,m,hg⟩ := h A B C ha ac bc rich
  obtain ⟨L,nl,hL⟩ := progression_line a g m
  refine ⟨L,nl,hg.trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hu,hp⟩ := mem_inter.mp hz
  exact mem_filter.mpr ⟨hu,hL z hp⟩

theorem line_of_progressions (p : ShaoProgressions) : ShaoLine := by
  simpa only [ShaoLine,ShaoCaps,capValue] using caps_of_progressions p

/-! A finite reduction to a local inverse problem.
The two inputs below are explicit hypotheses, not axioms or conclusions. -/

def differences (H : Finset ℂ) := (H ×ˢ H).image fun p : Pair => p.1 - p.2

/-- Ordered zero sums in U that do not lie entirely in any one piece. -/
def discarded (U : Finset ℂ) (F : Finset (Finset ℂ)) :=
  triples U U U \ F.biUnion (fun H => triples H H H)

/-- A consequence of an additive-energy decomposition. The pieces need not
cover U. Their number and the least piece size have no prescribed bounds. -/
def PieceDecomposition : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ U : Finset ℂ, ∃ F : Finset (Finset ℂ),
    (F : Set (Finset ℂ)).PairwiseDisjoint id ∧
    (∀ H ∈ F, H ⊆ U ∧ (differences H).card ≤ K * H.card) ∧
    ((discarded U F).card : ℝ) ≤ e * U.card^2

def meanSize (A B C : Finset ℂ) : ℝ := ((A.card:ℝ) + B.card + C.card) / 3

/-- Local comparison for sets with a bounded difference ratio. Piecewise
roles may have unequal sizes, so use the square of their mean size. -/
def PieceInverse : Prop :=
  ∀ K : ℕ, ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A B C : Finset ℂ,
    (differences (A ∪ B ∪ C)).card ≤ K * (A ∪ B ∪ C).card →
    comparison * (meanSize A B C)^2 + e * (↑(A ∪ B ∪ C).card:ℝ)^2 < (triples A B C).card →
    ∃ (a h : ℂ) (m : ℕ),
      d * (A ∪ B ∪ C).card ≤ (((A ∪ B ∪ C) ∩ progression a h m).card : ℝ)

private lemma total_inter {F : Finset (Finset ℂ)}
    (dis : (F : Set (Finset ℂ)).PairwiseDisjoint id) (S : Finset ℂ) :
    ∑ H ∈ F, ((S ∩ H).card:ℝ) ≤ S.card := by
  have h : (F : Set (Finset ℂ)).PairwiseDisjoint (fun H => S ∩ H) :=
    dis.mono (fun _ => inter_subset_right)
  have t : (∑ H ∈ F, (S ∩ H).card) ≤ S.card := by
    rw [← card_biUnion h]
    apply card_le_card
    intro x hx
    obtain ⟨H,_,hm⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hm).1
  exact_mod_cast t

theorem sum_mean_sq {F : Finset (Finset ℂ)}
    (dis : (F : Set (Finset ℂ)).PairwiseDisjoint id) (A B C : Finset ℂ) :
    (∑ H ∈ F, (meanSize (A ∩ H) (B ∩ H) (C ∩ H))^2) ≤ (meanSize A B C)^2 := by
  have nonneg (H : Finset ℂ) : 0 ≤ meanSize (A ∩ H) (B ∩ H) (C ∩ H) := by
    unfold meanSize; positivity
  have total : (∑ H ∈ F, meanSize (A ∩ H) (B ∩ H) (C ∩ H)) ≤ meanSize A B C := by
    unfold meanSize
    rw [← sum_div, sum_add_distrib, sum_add_distrib]
    linarith [total_inter dis A,total_inter dis B,total_inter dis C]
  exact (sum_sq_le_sq_sum_of_nonneg (fun H _ => nonneg H)).trans
    (pow_le_pow_left₀ (sum_nonneg (fun H _ => nonneg H)) total 2)

theorem triples_cover (A B C : Finset ℂ) (F : Finset (Finset ℂ)) :
    ((triples A B C).card:ℝ) ≤ (discarded (A ∪ B ∪ C) F).card +
      ∑ H ∈ F, ((triples (A ∩ H) (B ∩ H) (C ∩ H)).card : ℝ) := by
  let U := A ∪ B ∪ C
  let inside := fun H : Finset ℂ => triples (A ∩ H) (B ∩ H) (C ∩ H)
  have sub : triples A B C ⊆ discarded U F ∪ F.biUnion inside := by
    intro p hp
    obtain ⟨pab,pc⟩ := mem_filter.mp hp
    obtain ⟨pa,pb⟩ := mem_product.mp pab
    by_cases carried : p ∈ F.biUnion (fun H => triples H H H)
    · obtain ⟨H,hH,hm⟩ := mem_biUnion.mp carried
      obtain ⟨t,hc⟩ := mem_filter.mp hm
      obtain ⟨ha,hb⟩ := mem_product.mp t
      exact mem_union_right _ (mem_biUnion.mpr ⟨H,hH,mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_inter.mpr ⟨pa,ha⟩,mem_inter.mpr ⟨pb,hb⟩⟩,mem_inter.mpr ⟨pc,hc⟩⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_union_left _ (mem_union_left _ pa),
          mem_union_left _ (mem_union_right _ pb)⟩,mem_union_right _ pc⟩,carried⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=F) (t:=inside)) _))
  exact_mod_cast b

/-- If the losses are at most e times the squared union size, an excess
greater than twice this amount forces one large piece with local excess.
The proof weights each error allowance by the piece size times the full
union size, first to locate a piece and then to prove it is large. -/
theorem rich_piece {A B C : Finset ℂ} {F : Finset (Finset ℂ)}
    (dis : (F : Set (Finset ℂ)).PairwiseDisjoint id)
    (sub : ∀ H ∈ F, H ⊆ A ∪ B ∪ C)
    {e : ℝ} (he : 0 < e)
    (loss : ((discarded (A ∪ B ∪ C) F).card:ℝ) ≤ e * (↑(A ∪ B ∪ C).card:ℝ)^2)
    (rich : comparison * (meanSize A B C)^2 + 2*e*(↑(A ∪ B ∪ C).card:ℝ)^2 <
      (triples A B C).card) :
    ∃ H ∈ F, e * (A ∪ B ∪ C).card < (H.card:ℝ) ∧
      comparison * (meanSize (A ∩ H) (B ∩ H) (C ∩ H))^2 + e*(H.card:ℝ)^2 <
        (triples (A ∩ H) (B ∩ H) (C ∩ H)).card := by
  let U := A ∪ B ∪ C
  let mass := fun H => meanSize (A ∩ H) (B ∩ H) (C ∩ H)
  let t := fun H => ((triples (A ∩ H) (B ∩ H) (C ∩ H)).card:ℝ)
  have pos : 0 ≤ comparison := by rw [capValue]; linarith [low]
  have big : ∃ H ∈ F, comparison * (mass H)^2 + (e*U.card)*H.card < t H := by
    by_contra! all
    have s : (∑ H ∈ F, (H.card:ℝ)) ≤ U.card := by
      refine le_trans (le_of_eq ?_) (total_inter dis U)
      apply sum_congr rfl
      intro H hH
      rw [inter_eq_right.mpr (sub H hH)]
    have est := sum_le_sum all
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at est
    have z : (∑ H ∈ F, t H) ≤ comparison * (meanSize A B C)^2 + (e*U.card)*U.card :=
      est.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_mean_sq dis A B C) pos)
        (mul_le_mul_of_nonneg_left s (by positivity)))
    have cover : ((triples A B C).card:ℝ) ≤ (discarded U F).card + ∑ H ∈ F, t H :=
      triples_cover A B C F
    change ((discarded U F).card:ℝ) ≤ e*(U.card:ℝ)^2 at loss
    change comparison * (meanSize A B C)^2 + 2*e*(U.card:ℝ)^2 < (triples A B C).card at rich
    linarith only [cover,z,loss,rich]
  obtain ⟨H,hH,excess⟩ := big
  have top : t H ≤ (H.card:ℝ)^2 := by
    have b := card_filter_le ((A ∩ H) ×ˢ (B ∩ H)) (fun p => -(p.1+p.2) ∈ C ∩ H)
    rw [card_product] at b
    have k : (triples (A ∩ H) (B ∩ H) (C ∩ H)).card ≤ H.card*H.card :=
      b.trans (Nat.mul_le_mul (card_le_card inter_subset_right) (card_le_card inter_subset_right))
    rw [pow_two]
    unfold t
    exact_mod_cast k
  refine ⟨H,hH,?_,?_⟩
  · have lt : (e*U.card)*H.card < (H.card:ℝ)*H.card := by
      linarith only [top,excess,mul_nonneg pos (sq_nonneg (mass H))]
    exact lt_of_mul_lt_mul_right lt (by positivity)
  · have sz : (H.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card (sub H hH)
    have lo : e*(H.card:ℝ)^2 ≤ (e*U.card)*H.card := by
      rw [pow_two, ← mul_assoc]
      gcongr
    exact lt_of_le_of_lt (add_le_add le_rfl lo) excess

theorem progressions_of_pieces (decomp : PieceDecomposition) (inv : PieceInverse) :
    ShaoProgressions := by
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
  obtain ⟨a,g,m,w⟩ := hit
  refine ⟨a,g,m,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left large.le hd.le).trans
    (w.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right sub))))

/-- Additive energy, expressed as the sum of squared representation counts
for the negated pair sums. Negation just reindexes the usual sum. -/
def energy (A B : Finset ℂ) : ℕ :=
  ∑ z ∈ (A ×ˢ B).image (fun p : Pair => -(p.1+p.2)),
    (((A ×ˢ B).filter (fun p => -(p.1+p.2) = z)).card)^2

/-- Cauchy–Schwarz for the number of ordered zero sums. -/
theorem triples_energy (A B C : Finset ℂ) :
    (triples A B C).card ^ 2 ≤ C.card * energy A B := by
  let S := A ×ˢ B
  let g : Pair → ℂ := fun p => -(p.1+p.2)
  let w : ℂ → ℕ := fun z => (S.filter (fun p => g p = z)).card
  let D := C ∩ S.image g
  have e : (∑ z ∈ D, w z) = (triples A B C).card := by
    unfold w
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    ext p
    simp only [D, mem_filter, mem_inter]
    constructor
    · exact fun h => mem_filter.mpr ⟨h.1,h.2.1⟩
    · intro h
      obtain ⟨hp,hc⟩ := mem_filter.mp h
      exact ⟨hp,hc,mem_image_of_mem g hp⟩
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,e] at cs
  exact cs.trans (Nat.mul_le_mul (card_le_card inter_subset_left)
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; omega)))

theorem triples_small {A B U : Finset ℂ} {r : ℝ} (hr : 0 ≤ r)
    (small : (energy A B : ℝ) ≤ r^2 * U.card^3) :
    ((triples A B U).card : ℝ) ≤ r * U.card^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  have cs : ((triples A B U).card:ℝ)^2 ≤ (U.card:ℝ)*energy A B := by
    exact_mod_cast triples_energy A B U
  refine cs.trans ((mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ U.card)).trans ?_)
  exact le_of_eq (by ring)

/-- A partition hypothesis in the form used by the Green–Sisask method.
The number M of pieces is uniform in the second energy tolerance.
Noise is the part of U outside the union of all the pieces. -/
def EnergyDecomposition : Prop :=
  ∀ r : ℝ, 0 < r → ∃ M : ℕ, ∀ s : ℝ, 0 < s → ∃ K : ℕ,
    ∀ U : Finset ℂ, ∃ F : Finset (Finset ℂ), F.card ≤ M ∧
      (F : Set (Finset ℂ)).PairwiseDisjoint id ∧
      (∀ H ∈ F, H ⊆ U ∧ (differences H).card ≤ K * H.card) ∧
      (energy (U \ F.biUnion id) U : ℝ) ≤ r^2 * U.card^3 ∧
      ∀ p ∈ F.offDiag, (energy p.1 p.2 : ℝ) ≤ s^2 * U.card^3

private def crossPairs (U : Finset ℂ) (F : Finset (Finset ℂ)) :=
  F.offDiag.biUnion (fun p => triples p.1 p.2 U)

private def badPairs (U : Finset ℂ) (F : Finset (Finset ℂ)) :=
  triples (U \ F.biUnion id) U U ∪ crossPairs U F

-- A discarded zero sum either has a noise vertex or visits two distinct
-- pieces. Rotate its three vertices so that one of these events comes first.
private def cyclePair (p : Pair) : Pair := (p.2, -(p.1+p.2))

private lemma discard_rotate {U : Finset ℂ} {F : Finset (Finset ℂ)} {p : Pair}
    (hp : p ∈ discarded U F) :
    p ∈ badPairs U F ∨ cyclePair p ∈ badPairs U F ∨
      cyclePair (cyclePair p) ∈ badPairs U F := by
  obtain ⟨x,y⟩ := p
  obtain ⟨ht,notIn⟩ := mem_sdiff.mp hp
  obtain ⟨hab,hc⟩ := mem_filter.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let z := -(x+y)
  have yz : -(y+z) = x := by unfold z; ring
  have zx : -(z+x) = y := by unfold z; ring
  change z ∈ U at hc
  change (x,y) ∈ badPairs U F ∨ (y,z) ∈ badPairs U F ∨ (z,-(y+z)) ∈ badPairs U F
  rw [yz]
  by_contra! bad
  have locate (a b : ℂ) (u : a ∈ U) (v : b ∈ U) (w : -(a+b) ∈ U)
      (outside : (a,b) ∉ badPairs U F) : ∃ H ∈ F, a ∈ H := by
    by_contra missing
    apply outside
    apply mem_union_left
    have n : a ∉ F.biUnion id := fun h => missing (mem_biUnion.mp h)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨u,n⟩,v⟩,w⟩
  have same (a b : ℂ) (w : -(a+b) ∈ U) (outside : (a,b) ∉ badPairs U F)
      (H J : Finset ℂ) (hH : H ∈ F) (hJ : J ∈ F) (ha : a ∈ H) (hb : b ∈ J) :
      H = J := by
    by_contra ne
    exact outside (mem_union_right _ (mem_biUnion.mpr ⟨(H,J),mem_offDiag.mpr ⟨hH,hJ,ne⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,w⟩⟩))
  obtain ⟨H,hH,hx⟩ := locate x y ha hb hc bad.1
  obtain ⟨J,hJ,hy⟩ := locate y z hb hc (yz.symm ▸ ha) bad.2.1
  obtain ⟨K,hK,hz⟩ := locate z x hc ha (zx.symm ▸ hb) bad.2.2
  obtain rfl := same x y hc bad.1 H J hH hJ hx hy
  obtain rfl := same y z (yz.symm ▸ ha) bad.2.1 H K hH hK hy hz
  exact notIn (mem_biUnion.mpr ⟨H,hH,mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hz⟩⟩)

private lemma discard_bound (U : Finset ℂ) (F : Finset (Finset ℂ)) :
    (discarded U F).card ≤ 3 * (badPairs U F).card := by
  let D := badPairs U F
  let R := cyclePair
  have third (p : Pair) : R (R (R p)) = p := by
    apply Prod.ext <;> simp only [R,cyclePair] <;> ring
  have sub : discarded U F ⊆ D ∪ D.image R ∪ D.image (R ∘ R) := by
    intro p hp
    rcases discard_rotate hp with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_image.mpr ⟨R p,h,third p⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨R (R p),h,third p⟩))
  have total := (card_le_card sub).trans (card_union_le _ _)
  have a : (D.image R).card ≤ D.card := card_image_le
  have b : (D.image (R ∘ R)).card ≤ D.card := card_image_le
  have c := card_union_le D (D.image R)
  change (discarded U F).card ≤ 3 * D.card
  omega

/-- Explicit cost of noise and triples touching distinct pieces. -/
theorem discarded_energy {U : Finset ℂ} {F : Finset (Finset ℂ)}
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (noise : (energy (U \ F.biUnion id) U : ℝ) ≤ r^2 * U.card^3)
    (cross : ∀ p ∈ F.offDiag, (energy p.1 p.2 : ℝ) ≤ s^2 * U.card^3) :
    ((discarded U F).card:ℝ) ≤ 3 * (r + F.card^2*s) * U.card^2 := by
  have crossBound : ((crossPairs U F).card:ℝ) ≤ (F.card:ℝ)^2 * (s * U.card^2) := by
    have u : ((crossPairs U F).card:ℝ) ≤
        ∑ p ∈ F.offDiag, ((triples p.1 p.2 U).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    have v : (F.offDiag.card:ℝ) ≤ (F.card:ℝ)^2 := by
      exact_mod_cast (show F.offDiag.card ≤ F.card^2 by rw [offDiag_card,pow_two]; omega)
    refine u.trans ((sum_le_sum fun p hp => triples_small hs (cross p hp)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right v (by positivity)
  have noiseBound := triples_small hr noise
  have b : ((badPairs U F).card:ℝ) ≤ (triples (U \ F.biUnion id) U U).card +
      ((crossPairs U F).card:ℝ) := by
    unfold badPairs
    exact_mod_cast card_union_le _ _
  have t : ((discarded U F).card:ℝ) ≤ 3 * (badPairs U F).card := by
    exact_mod_cast discard_bound U F
  linarith only [t,b,noiseBound,crossBound]

theorem pieces_of_energy (input : EnergyDecomposition) : PieceDecomposition := by
  intro e he
  obtain ⟨M,hM⟩ := input (e/6) (by positivity)
  let s := e / (6*((M:ℝ)^2+1))
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨K,hK⟩ := hM s hs
  refine ⟨K,?_⟩
  intro U
  obtain ⟨F,fm,dis,info,noise,cross⟩ := hK U
  refine ⟨F,dis,info,(discarded_energy (by positivity) hs.le noise cross).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (F.card:ℝ)^2 ≤ (M:ℝ)^2 + 1 := by
    have h' : (F.card:ℝ)^2 ≤ (M:ℝ)^2 := by gcongr
    linarith
  have v : ((M:ℝ)^2 + 1) * s = e / 6 := by
    unfold s
    field_simp
  linarith only [mul_le_mul_of_nonneg_right h hs.le,v]

/-- Equilateral upper input from two independent additive-combinatorics
hypotheses. Neither of the hypotheses is silently assumed elsewhere. -/
theorem caps_of_energy (decomp : EnergyDecomposition) (inv : PieceInverse) : ShaoCaps :=
  caps_of_progressions (progressions_of_pieces (pieces_of_energy decomp) inv)

end Equi
