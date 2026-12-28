import Lens

open MeasureTheory Set Metric
open scoped ENNReal
namespace Equi
noncomputable section

/-- Ordered pairs whose three displacements lie in the open unit disc. -/
def unitDomain : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 ∧ ‖p.1+p.2‖ < 1}

/-- The region where the first of the three displacements is uniquely longest. -/
def longSlice : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < ‖p.1‖ ∧ ‖p.1+p.2‖ < ‖p.1‖}

theorem measLong : MeasurableSet longSlice := by
  exact (measurableSet_lt measurable_fst.norm measurable_const).inter
    ((measurableSet_lt measurable_snd.norm measurable_fst.norm).inter
      (measurableSet_lt (measurable_fst.add measurable_snd).norm measurable_fst.norm))

private def flipRight (p : ℂ × ℂ) : ℂ × ℂ := (p.1,-(p.1+p.2))

private def flipLeft (p : ℂ × ℂ) : ℂ × ℂ := (-(p.1+p.2),p.2)

private theorem swapVol :
    MeasurePreserving (Prod.swap : ℂ × ℂ → ℂ × ℂ) volume volume :=
  Measure.measurePreserving_swap

private theorem flipRightVol : MeasurePreserving flipRight volume volume :=
  ((MeasurePreserving.id (volume : Measure ℂ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℂ))).comp
      (measurePreserving_prod_add volume volume)

private theorem flipLeftVol : MeasurePreserving flipLeft volume volume := by
  have eq : flipLeft = Prod.swap ∘ flipRight ∘ Prod.swap := by
    funext p
    simp [flipLeft,flipRight,add_comm]
  rw [eq]
  exact swapVol.comp (flipRightVol.comp swapVol)

/-- For fixed x, the exceptional section is a single circle, even
when its radius is zero. -/
private theorem noTie : ∀ᵐ p : ℂ × ℂ ∂volume, ‖p.1‖ ≠ ‖p.2‖ := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply Measure.measure_prod_null_of_ae_null
    (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm)
  apply Filter.Eventually.of_forall
  intro x
  have eq : Prod.mk x ⁻¹' {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = sphere (0 : ℂ) ‖x‖ := by
    ext y
    simp [eq_comm]
  change volume (Prod.mk x ⁻¹' {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖}) = 0
  rw [eq,Measure.addHaar_sphere]

private theorem uniqueLengths : ∀ᵐ p : ℂ × ℂ ∂volume,
    ‖p.1‖ ≠ ‖p.2‖ ∧ ‖p.1‖ ≠ ‖p.1+p.2‖ ∧ ‖p.1+p.2‖ ≠ ‖p.2‖ := by
  filter_upwards [noTie,flipRightVol.quasiMeasurePreserving.ae noTie,
    flipLeftVol.quasiMeasurePreserving.ae noTie] with p a b c
  simp only [flipRight,flipLeft,norm_neg] at b c
  exact ⟨a,b,c⟩

private theorem secondMem (p : ℂ × ℂ) :
    p ∈ Prod.swap ⁻¹' longSlice ↔ ‖p.2‖ < 1 ∧ ‖p.1‖ < ‖p.2‖ ∧ ‖p.1+p.2‖ < ‖p.2‖ := by
  change (‖p.2‖ < 1 ∧ ‖p.1‖ < ‖p.2‖ ∧ ‖p.2+p.1‖ < ‖p.2‖) ↔ _
  rw [add_comm p.2 p.1]

private theorem thirdMem (p : ℂ × ℂ) :
    p ∈ flipLeft ⁻¹' longSlice ↔
      ‖p.1+p.2‖ < 1 ∧ ‖p.2‖ < ‖p.1+p.2‖ ∧ ‖p.1‖ < ‖p.1+p.2‖ := by
  simp only [mem_preimage,longSlice,mem_setOf_eq,flipLeft,norm_neg,
    show -(p.1+p.2)+p.2 = -p.1 by ring]

private theorem splitByLongest :
    unitDomain =ᵐ[volume] (longSlice ∪ Prod.swap ⁻¹' longSlice ∪ flipLeft ⁻¹' longSlice : Set (ℂ × ℂ)) := by
  filter_upwards [uniqueLengths] with p hp
  obtain ⟨a,b,c⟩ := hp
  apply propext
  change p ∈ unitDomain ↔ p ∈ longSlice ∪ Prod.swap ⁻¹' longSlice ∪ flipLeft ⁻¹' longSlice
  rw [mem_union,mem_union,secondMem,thirdMem]
  simp only [unitDomain,longSlice,mem_setOf_eq]
  constructor
  · rintro ⟨x,y,z⟩
    rcases lt_or_gt_of_ne a with l|l
    · rcases lt_or_gt_of_ne c with m|m
      · exact Or.inl (Or.inr ⟨y,l,m⟩)
      · exact Or.inr ⟨z,m,l.trans m⟩
    · rcases lt_or_gt_of_ne b with m|m
      · exact Or.inr ⟨z,l.trans m,m⟩
      · exact Or.inl (Or.inl ⟨x,l,m⟩)
  · rintro ((⟨x,y,z⟩|⟨x,y,z⟩)|⟨x,y,z⟩)
    · exact ⟨x,y.trans x,z.trans x⟩
    · exact ⟨y.trans x,x,z.trans x⟩
    · exact ⟨z.trans x,y.trans x,x⟩

/-- The three choices of longest displacement have equal volume and
cover the unit domain apart from the null set of tied lengths. -/
theorem byLongest : volume unitDomain = 3 * volume longSlice := by
  have d : Disjoint longSlice (Prod.swap ⁻¹' longSlice) := by
    refine Set.disjoint_left.mpr ?_
    intro p h s
    exact lt_asymm h.2.1 ((secondMem p).mp s).2.1
  have t : Disjoint (longSlice ∪ Prod.swap ⁻¹' longSlice) (flipLeft ⁻¹' longSlice) := by
    refine Set.disjoint_left.mpr ?_
    intro p h v
    obtain ⟨_,a,b⟩ := (thirdMem p).mp v
    rcases h with h|h
    · exact lt_asymm h.2.2 b
    · exact lt_asymm ((secondMem p).mp h).2.2 a
  rw [measure_congr splitByLongest,
    measure_union t (measLong.preimage flipLeftVol.measurable),
    measure_union d (measLong.preimage swapVol.measurable),
    swapVol.measure_preimage measLong.nullMeasurableSet,
    flipLeftVol.measure_preimage measLong.nullMeasurableSet]
  ring

end
end Equi
