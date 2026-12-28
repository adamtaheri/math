import Comparison

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Referee
open Equi

/-- Count all ordered zero-sum tuples, allowing repeated entries. -/
def tuples (A B C : Finset ℂ) :=
  (A ×ˢ (B ×ˢ C)).filter fun t => t.1 + t.2.1 + t.2.2 = 0

theorem tupleCount (A B C : Finset ℂ) :
    (tuples A B C).card = (triples A B C).card := by
  symm
  apply Finset.card_bij (fun t _ => (t.1,t.2,-(t.1+t.2)))
  · rintro ⟨x,y⟩ ht
    simp only [tuples,mem_filter,mem_product,add_neg_cancel,and_true]
    simpa only [triples,mem_filter,mem_product,and_assoc] using ht
  · intro p _ q _ h
    exact Prod.ext (congrArg (fun t : ℂ × ℂ × ℂ => t.1) h) (congrArg (fun t : ℂ × ℂ × ℂ => t.2.1) h)
  · rintro ⟨x,y,z⟩ hm
    simp only [tuples,mem_filter,mem_product] at hm
    obtain ⟨⟨a,b,c⟩,e⟩ := hm
    have h : -(x+y) = z := (eq_neg_of_add_eq_zero_right e).symm
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,h.symm ▸ c⟩,by simp [h]⟩

/-- An equivalent version with the comparison evaluated and the three
free finite-set roles written out explicitly. N is the union cardinality. -/
def Normalized : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A B C : Finset ℂ,
    0 < A.card → A.card = C.card → B.card = C.card →
    let U := A ∪ B ∪ C
    (tuples A B C).card ≥ (1-3*Real.sqrt 3/(4*Real.pi))*(C.card:ℝ)^2 +
       ε*(U.card:ℝ)^2 →
    ∃ a h : ℂ, ∃ m : ℕ, δ*(U.card:ℝ) ≤ ((U ∩ progression a h m).card:ℝ)

theorem normalizedOfProgressions (input : ShaoProgressions) : Normalized := by
  intro e he
  obtain ⟨d,hd,g⟩ := input (e/2) (by positivity)
  refine ⟨d,hd,?_⟩
  intro A B C ha ac bc U rich
  apply g A B C ha ac bc
  have hu : 0 < U.card := by
    have sub : A ⊆ U := fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))
    exact ha.trans_le (card_le_card sub)
  have gap : e/2 * (U.card:ℝ)^2 < e * (U.card:ℝ)^2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  rw [tupleCount] at rich
  rw [capValue,beta]
  exact lt_of_lt_of_le (add_lt_add_left gap _) rich

theorem closedOfNormalized (input : Normalized) : ShaoClosed := by
  intro e he
  obtain ⟨d,hd,g⟩ := input e he
  refine ⟨d,hd,?_⟩
  intro A B C ha ac bc R hr area rich
  have a : Real.pi * R^2 = (C.card:ℝ) := by
    rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le] at area
    simpa [NNReal.pi,mul_comm] using area
  rw [closedVolume hr,a] at rich
  apply g A B C ha ac bc
  rw [tupleCount]
  exact rich

theorem normalizedIff : Normalized ↔ ShaoClosed :=
  ⟨closedOfNormalized, fun h => normalizedOfProgressions (progression_of_closed h)⟩

theorem fromPieces (d : EnergyDecomposition) (i : PieceInverse) : ShaoClosed :=
  closedOfNormalized (normalizedOfProgressions
    (progressions_of_pieces (pieces_of_energy d) i))

/-- The richness inequality has actual instances even with full overlap. -/
theorem singleton :
    let A : Finset ℂ := {0}
    beta*(A.card:ℝ)^2 + (1/10:ℝ)*((A ∪ A ∪ A).card:ℝ)^2 < (tuples A A A).card := by
  have b : beta < 9/10 := by
    have lo : 1 ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rw [beta,sub_lt_comm,lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  simpa [tupleCount,triples,filter_singleton] using (show beta+1/10 < 1 by linarith)

#print axioms tupleCount
#print axioms normalizedIff
#print axioms fromPieces
#print axioms singleton
end Referee
