import EnergyExtract

open Finset
noncomputable section
namespace Equi

/-! The two finite iterations in the energy decomposition. All constants
in the first iteration are chosen before the cross-energy tolerance s.
The second iteration preserves the covered set exactly. -/

private structure FamilyBound (c C : ℝ) (X : Finset ℂ)
    (F : Finset (Finset ℂ)) : Prop where
  sep : (F : Set (Finset ℂ)).PairwiseDisjoint id
  sub : ∀ H ∈ F, H ⊆ X
  lower : ∀ H ∈ F, c * (X.card : ℝ) ≤ H.card
  upper : ∀ H ∈ F, (differences H).card ≤ C * (X.card : ℝ)

private lemma addDisjointPiece {F : Finset (Finset ℂ)} {H : Finset ℂ}
    (h : (F : Set (Finset ℂ)).PairwiseDisjoint id)
    (d : ∀ J ∈ F, Disjoint H J) :
    (↑(insert H F) : Set (Finset ℂ)).PairwiseDisjoint id := by
  intro A ha B hb ne
  change A ∈ insert H F at ha
  change B ∈ insert H F at hb
  rcases mem_insert.mp ha with rfl | a
  · rcases mem_insert.mp hb with rfl | b
    · exact (ne rfl).elim
    · exact d _ b
  · rcases mem_insert.mp hb with rfl | b
    · exact (d _ a).symm
    · exact h a b ne

/-- Maximize the size of the covered set among admissible families.
If the noise still has too much energy, one more extraction improves it. -/
private theorem extractFamily {r c C : ℝ} (hc : 0 < c)
    (extract : ∀ U X : Finset ℂ, U ⊆ X →
      r^2 * (X.card:ℝ)^3 < (energy U X:ℝ) →
      ∃ H : Finset ℂ, H ⊆ U ∧ c * (X.card:ℝ) ≤ H.card ∧
        (differences H).card ≤ C * (X.card:ℝ))
    (X : Finset ℂ) (nx : 0 < (X.card:ℝ)) :
    ∃ F : Finset (Finset ℂ), FamilyBound c C X F ∧
      (energy (X \ F.biUnion id) X : ℝ) ≤ r^2 * X.card^3 := by
  classical
  let families := X.powerset.powerset.filter (FamilyBound c C X)
  have eligible {F : Finset (Finset ℂ)} (h : FamilyBound c C X F) : F ∈ families :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun H hH => mem_powerset.mpr (h.sub H hH)),h⟩
  have ne : families.Nonempty := by
    exact ⟨∅,eligible ⟨by simp,by simp,by simp,by simp⟩⟩
  obtain ⟨F,hF,best⟩ := exists_max_image families (fun G => (G.biUnion id).card) ne
  have ok : FamilyBound c C X F := (mem_filter.mp hF).2
  refine ⟨F,ok,?_⟩
  by_contra! large
  obtain ⟨H,hH,lo,hi⟩ := extract _ X sdiff_subset large
  have dis : Disjoint H (F.biUnion id) :=
    disjoint_left.mpr (fun _ hu => (mem_sdiff.mp (hH hu)).2)
  have sep : ∀ J ∈ F, Disjoint H J := by
    intro J hj
    exact disjoint_left.mpr (fun z hz hJ =>
      disjoint_left.mp dis hz (mem_biUnion.mpr ⟨J,hj,hJ⟩))
  have plus : FamilyBound c C X (insert H F) := by
    refine ⟨addDisjointPiece ok.sep sep,?_,?_,?_⟩
    · rw [forall_mem_insert]
      exact ⟨hH.trans sdiff_subset,ok.sub⟩
    · rw [forall_mem_insert]
      exact ⟨lo,ok.lower⟩
    · rw [forall_mem_insert]
      exact ⟨hi,ok.upper⟩
  have bad := best _ (eligible plus)
  rw [biUnion_insert,id_eq,card_union_of_disjoint dis] at bad
  have pos : 0 < H.card := by exact_mod_cast (mul_pos hc nx).trans_le lo
  omega

/-- Each disjoint piece consumes at least c times the size of X. -/
private lemma boundPieces {c C : ℝ} {X : Finset ℂ} {F : Finset (Finset ℂ)}
    (h : FamilyBound c C X F) (hc : 0 < c) (nx : 0 < (X.card:ℝ)) :
    (F.card:ℝ) ≤ 1/c := by
  have sub : F.biUnion id ⊆ X := by
    intro z hz
    obtain ⟨H,hH,hm⟩ := mem_biUnion.mp hz
    exact h.sub H hH hm
  have mass := card_le_card sub
  rw [card_biUnion h.sep] at mass
  have realMass : ∑ H ∈ F, (H.card:ℝ) ≤ X.card := by exact_mod_cast mass
  have lower := (sum_le_sum h.lower).trans realMass
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at lower
  apply (le_div_iff₀ hc).mpr
  exact le_of_mul_le_mul_right (lower.trans_eq (one_mul _).symm) nx

/-- Replace two different members by their union and keep all other
members. The number of members drops and the noise is unchanged. -/
private theorem mergeFamily {c C D : ℝ} {X A B : Finset ℂ}
    {F : Finset (Finset ℂ)} (h : FamilyBound c C X F) (cd : C ≤ D)
    (a : A ∈ F) (b : B ∈ F) (ne : A ≠ B)
    (bound : (differences (A ∪ B)).card ≤ D * (X.card:ℝ)) :
    ∃ G : Finset (Finset ℂ), G.card < F.card ∧ FamilyBound c D X G ∧
      G.biUnion id = F.biUnion id := by
  let R := (F.erase A).erase B
  have be : B ∈ F.erase A := mem_erase.mpr ⟨ne.symm,b⟩
  have sub : R ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
  have sep : (R : Set (Finset ℂ)).PairwiseDisjoint id :=
    fun _ hx _ hy hn => h.sep (sub hx) (sub hy) hn
  have dis (H : Finset ℂ) (hh : H ∈ R) : Disjoint (A ∪ B) H := by
    obtain ⟨nb,ha⟩ := mem_erase.mp hh
    have na := (mem_erase.mp ha).1
    exact disjoint_union_left.mpr ⟨h.sep a (sub hh) na.symm,h.sep b (sub hh) nb.symm⟩
  refine ⟨insert (A ∪ B) R,?_,⟨addDisjointPiece sep dis,?_,?_,?_⟩,?_⟩
  · have ub := card_insert_le (A ∪ B) R
    have rr : R.card = (F.card - 1) - 1 := by
      unfold R
      rw [card_erase_of_mem be,card_erase_of_mem a]
    have pos := card_pos.mpr (show (F.erase A).Nonempty from ⟨B,be⟩)
    rw [card_erase_of_mem a] at pos
    omega
  · rw [forall_mem_insert]
    exact ⟨union_subset (h.sub _ a) (h.sub _ b),
      fun H hh => h.sub H (sub hh)⟩
  · have lo : (A.card:ℝ) ≤ (A ∪ B).card :=
      Nat.cast_le.mpr (card_le_card subset_union_left)
    rw [forall_mem_insert]
    exact ⟨(h.lower _ a).trans lo,fun H hh => h.lower H (sub hh)⟩
  · rw [forall_mem_insert]
    exact ⟨bound,fun H hh =>
      (h.upper H (sub hh)).trans (mul_le_mul_of_nonneg_right cd (by positivity))⟩
  · have old : insert A (insert B R) = F := by
      unfold R
      rw [insert_erase be,insert_erase a]
    calc
      _ = (insert A (insert B R)).biUnion id := by
        simp only [biUnion_insert,id_eq,union_assoc]
      _ = F.biUnion id := by rw [old]

/-- A uniform bound after all merges. Inducting on the number allowed
makes the new constant independent of X and the choice of merges. -/
private theorem finishMerges {s c : ℝ}
    (step : ∀ C : ℝ, 0 < C → ∃ D : ℝ, C ≤ D ∧
      ∀ A B X : Finset ℂ, A ⊆ X → B ⊆ X →
      (differences A).card ≤ C * (X.card:ℝ) →
      (differences B).card ≤ C * (X.card:ℝ) →
      s^2 * (X.card:ℝ)^3 < (energy A B:ℝ) →
      (differences (A ∪ B)).card ≤ D * (X.card:ℝ))
    (n : ℕ) (C : ℝ) (hc : 0 < C) :
    ∃ D : ℝ, C ≤ D ∧ ∀ (X : Finset ℂ) (F : Finset (Finset ℂ)),
      F.card ≤ n → FamilyBound c C X F →
      ∃ G : Finset (Finset ℂ), G.card ≤ F.card ∧ FamilyBound c D X G ∧
        G.biUnion id = F.biUnion id ∧
        ∀ p ∈ G.offDiag, (energy p.1 p.2 : ℝ) ≤ s^2 * X.card^3 := by
  induction n generalizing C with
  | zero =>
    refine ⟨C,le_rfl,?_⟩
    intro X F size h
    have none : F = ∅ := card_eq_zero.mp (by omega)
    exact ⟨F,le_rfl,h,rfl,by simp [none]⟩
  | succ n ih =>
    obtain ⟨D,cd,merge⟩ := step C hc
    obtain ⟨L,dl,done⟩ := ih D (hc.trans_le cd)
    have cl := cd.trans dl
    refine ⟨L,cl,?_⟩
    intro X F size h
    by_cases cross : ∀ p ∈ F.offDiag, (energy p.1 p.2 : ℝ) ≤ s^2 * X.card^3
    · exact ⟨F,le_rfl,⟨h.sep,h.sub,h.lower,
        fun H hh => (h.upper H hh).trans (mul_le_mul_of_nonneg_right cl (by positivity))⟩,
        rfl,cross⟩
    push_neg at cross
    obtain ⟨⟨A,B⟩,hp,rich⟩ := cross
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
    have bound := merge A B X (h.sub _ ha) (h.sub _ hb) (h.upper _ ha) (h.upper _ hb) rich
    obtain ⟨R,smaller,good,same⟩ := mergeFamily h cd ha hb ne bound
    obtain ⟨G,gsize,hG,cover,low⟩ := done X R (by omega) good
    exact ⟨G,gsize.trans smaller.le,hG,cover.trans same,low⟩

/-- Extraction fixes the number of pieces before the second tolerance is
chosen. Merging then changes only the difference bound and the partition. -/
theorem decomposeOfSteps
    (extStep : ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ U X : Finset ℂ, U ⊆ X → r^2 * (X.card:ℝ)^3 < (energy U X:ℝ) →
      ∃ H : Finset ℂ, H ⊆ U ∧ c * (X.card:ℝ) ≤ H.card ∧
        (differences H).card ≤ C * (X.card:ℝ))
    (mergeStep : ∀ s : ℝ, 0 < s → ∀ C : ℝ, 0 < C → ∃ D : ℝ, C ≤ D ∧
      ∀ A B X : Finset ℂ, A ⊆ X → B ⊆ X →
      (differences A).card ≤ C * (X.card:ℝ) →
      (differences B).card ≤ C * (X.card:ℝ) →
      s^2 * (X.card:ℝ)^3 < (energy A B:ℝ) →
      (differences (A ∪ B)).card ≤ D * (X.card:ℝ)) :
    EnergyDecomposition := by
  intro r hr
  obtain ⟨c,hc,C,hC,extract⟩ := extStep r hr
  obtain ⟨M,m⟩ := exists_nat_gt (1/c)
  refine ⟨M,?_⟩
  intro s hs
  obtain ⟨D,_,done⟩ := finishMerges (c:=c) (mergeStep s hs) M C hC
  obtain ⟨K,k⟩ := exists_nat_gt (D/c)
  refine ⟨K,?_⟩
  intro X
  by_cases empty : X = ∅
  · subst X
    exact ⟨∅,by simp [energy]⟩
  have nx : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨F,hF,noise⟩ := extractFamily hc extract X nx
  have fm : F.card ≤ M := Nat.cast_le.mp ((boundPieces hF hc nx).trans m.le)
  obtain ⟨G,gf,hG,same,cross⟩ := done X F fm hF
  refine ⟨G,gf.trans fm,hG.sep,?_,by rw [same]; exact noise,cross⟩
  intro H hh
  refine ⟨hG.sub H hh,?_⟩
  have dc : D ≤ (K:ℝ) * c := ((div_lt_iff₀ hc).mp k).le
  have b : ((differences H).card:ℝ) ≤ (K:ℝ) * H.card := calc
    _ ≤ D * (X.card:ℝ) := hG.upper H hh
    _ ≤ ((K:ℝ) * c) * (X.card:ℝ) := mul_le_mul_of_nonneg_right dc nx.le
    _ = (K:ℝ) * (c * X.card) := mul_assoc _ _ _
    _ ≤ (K:ℝ) * H.card := mul_le_mul_of_nonneg_left (hG.lower H hh) (by positivity)
  exact_mod_cast b

#print axioms decomposeOfSteps
end Equi
