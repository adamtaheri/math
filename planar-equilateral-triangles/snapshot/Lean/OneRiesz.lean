import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory
noncomputable section
namespace Steiner

def sums {E : Type} [Add E] (A B C : Set E) :=
  {p : E × E | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ C}

def center (a : ℝ) : Set ℝ := Set.Ioo (-(a/2)) (a/2)

open Filter Set
open scoped ENNReal

namespace RowProof

/-- The distribution function of a finite restriction of Lebesgue measure
is 1-Lipschitz, even when the underlying set is unbounded. -/
private lemma continuous_cut (A : Set ℝ) (fa : volume A ≠ ⊤) :
    Continuous (fun x : ℝ => (volume.restrict A).real (Iic x)) := by
  let μ := volume.restrict A
  haveI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact fa.lt_top⟩
  have step (x y : ℝ) (h : x ≤ y) :
      dist (μ.real (Iic x)) (μ.real (Iic y)) ≤ dist x y := by
    have sub : Iic x ⊆ Iic y := Iic_subset_Iic.mpr h
    have mono := measureReal_mono (μ:=μ) sub
    have len : μ.real (Ioc x y) ≤ volume.real (Ioc x y) :=
      ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (Measure.restrict_le_self _)
    rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)] at len
    have split := measureReal_inter_add_diff (μ:=μ) (s:=Iic y) (t:=Iic x) measurableSet_Iic
    rw [inter_eq_self_of_subset_right sub, Iic_diff_Iic] at split
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr mono),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  apply LipschitzWith.continuous (K:=1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · exact step x y h
  · rw [dist_comm,dist_comm x y]
    exact step y x h

/-- Every strictly interior mass is attained by a left-hand cut. -/
private lemma quantile {A : Set ℝ} (fa : volume A ≠ ⊤)
    {k : ℝ} (hk : 0 < k) (hka : k < volume.real A) :
    ∃ u : ℝ, volume.real (A ∩ Iic u) = k := by
  let μ := volume.restrict A
  have fin : μ univ ≠ ⊤ := by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact fa
  haveI : IsFiniteMeasure μ := ⟨fin.lt_top⟩
  have total : μ.real univ = volume.real A := measureReal_restrict_apply_univ A
  have upper : Tendsto (fun x => μ.real (Iic x)) atTop (nhds (μ.real univ)) :=
    (ENNReal.tendsto_toReal fin).comp (tendsto_measure_Iic_atTop μ)
  have lower : Tendsto (fun x => μ.real (Ici x)) atBot (nhds (μ.real univ)) :=
    (ENNReal.tendsto_toReal fin).comp (tendsto_measure_Ici_atBot μ)
  obtain ⟨b,hb⟩ := ((tendsto_order.mp upper).1 k (by rwa [total])).exists
  obtain ⟨a,ha⟩ := ((tendsto_order.mp lower).1 (μ.real univ-k) (by linarith)).exists
  have lo : μ.real (Iic (a-1)) ≤ k := by
    have sub : Iic (a-1) ⊆ (Ici a)ᶜ := by
      intro x hx
      exact fun h => (show a ≤ a-1 from h.trans hx).not_gt (by linarith)
    have m := measureReal_mono (μ:=μ) sub
    rw [measureReal_compl measurableSet_Ici] at m
    linarith
  obtain ⟨u,hu⟩ := intermediate_value_univ (a-1) b (continuous_cut A fa)
    (show k ∈ Icc (μ.real (Iic (a-1))) (μ.real (Iic b)) from ⟨lo,hb.le⟩)
  refine ⟨u,?_⟩
  change (volume.restrict A).real (Iic u) = k at hu
  rw [measureReal_restrict_apply measurableSet_Iic, inter_comm] at hu
  exact hu

private lemma cut_right {A : Set ℝ} (fa : volume A ≠ ⊤)
    {u k : ℝ} (h : volume.real (A ∩ Iic u) = k) :
    volume.real (A ∩ Ioi u) = volume.real A - k := by
  have m := measureReal_inter_add_diff (μ:=volume) (s:=A) (t:=Iic u) measurableSet_Iic fa
  rw [diff_eq, compl_Iic, h] at m
  linarith

private def leftStrip (A C : Set ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ A ∧ p.1 + p.2 ∈ C}

private def rightStrip (B C : Set ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ B ∧ p.1 + p.2 ∈ C}

private lemma left_meas {A C : Set ℝ} (ha : MeasurableSet A) (hc : MeasurableSet C) :
    MeasurableSet (leftStrip A C) :=
  (ha.preimage measurable_fst).inter (hc.preimage (measurable_fst.add measurable_snd))

private lemma right_meas {B C : Set ℝ} (hb : MeasurableSet B) (hc : MeasurableSet C) :
    MeasurableSet (rightStrip B C) :=
  (hb.preimage measurable_snd).inter (hc.preimage (measurable_fst.add measurable_snd))

private lemma left_volume {A C : Set ℝ} (ha : MeasurableSet A) (hc : MeasurableSet C) :
    volume (leftStrip A C) = volume A * volume C := by
  rw [Measure.volume_eq_prod]
  exact ((measurePreserving_prod_add (volume : Measure ℝ) volume).measure_preimage
    (ha.prod hc).nullMeasurableSet).trans (Measure.prod_prod _ _)

private lemma right_volume {B C : Set ℝ} (hb : MeasurableSet B) (hc : MeasurableSet C) :
    volume (rightStrip B C) = volume B * volume C := by
  rw [Measure.volume_eq_prod]
  exact ((measurePreserving_prod_add_swap_right (volume : Measure ℝ) volume).measure_preimage
    (hb.prod hc).nullMeasurableSet).trans (Measure.prod_prod _ _)

/-- Cut A from the left at u and B from the right at v. On each sum
level the two strips are nested. Their union is controlled by the first
one below u+v and the second one above u+v. -/
private def cover (A B C : Set ℝ) (u v : ℝ) :=
  ((A ∩ Ioi u) ×ˢ (B ∩ Iic v)) ∪
    (leftStrip (A ∩ Iic u) (C ∩ Iic (u+v)) ∪ rightStrip (B ∩ Ioi v) (C ∩ Ioi (u+v)))

private lemma sums_subset (A B C : Set ℝ) (u v : ℝ) :
    sums A B C ⊆ cover A B C u v := by
  rintro ⟨x,y⟩ ⟨ha,hb,hc⟩
  change x ∈ A at ha
  change y ∈ B at hb
  change x+y ∈ C at hc
  rcases le_or_gt (x+y) (u+v) with lo|hi
  · rcases le_or_gt x u with h|h
    · exact Or.inr (Or.inl ⟨⟨ha,h⟩,hc,lo⟩)
    · exact Or.inl ⟨⟨ha,h⟩,hb,show y ≤ v by linarith⟩
  · rcases le_or_gt y v with h|h
    · exact Or.inl ⟨⟨ha,show u < x by linarith⟩,hb,h⟩
    · exact Or.inr (Or.inr ⟨⟨hb,h⟩,hc,hi⟩)

private lemma cover_volume {A B C : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C) (u v : ℝ)
    (equal : volume (A ∩ Iic u) = volume (B ∩ Ioi v)) :
    volume (cover A B C u v) = volume (A ∩ Ioi u) * volume (B ∩ Iic v) +
      volume (A ∩ Iic u) * volume C := by
  have ha' := ha.inter (measurableSet_Iic (a:=u))
  have hb' := hb.inter (measurableSet_Ioi (a:=v))
  have hl := hc.inter (measurableSet_Iic (a:=u+v))
  have hr := hc.inter (measurableSet_Ioi (a:=u+v))
  have split : volume (C ∩ Iic (u+v)) + volume (C ∩ Ioi (u+v)) = volume C := by
    rw [← measure_union _ hr, ← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
    exact Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (mem_Iic.mp h.2) (mem_Ioi.mp k.2)
  unfold cover
  rw [measure_union _ ((left_meas ha' hl).union (right_meas hb' hr)),
    measure_union _ (right_meas hb' hr), left_volume ha' hl, right_volume hb' hr, ← equal,
    ← mul_add, split, Measure.volume_eq_prod, Measure.prod_prod]
  · exact Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (mem_Iic.mp h.2.2) (mem_Ioi.mp k.2.2)
  · rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (mem_Iic.mp k.1.2) (mem_Ioi.mp h.1.2),
      Set.disjoint_left.mpr fun _ h k => not_lt_of_ge (mem_Iic.mp h.2.2) (mem_Ioi.mp k.1.2)⟩

private lemma finite_volume {S : Set ℝ} (hs : volume S ≠ ⊤)
    {a : ℝ} (h : volume.real S = a) : volume S = ENNReal.ofReal a := by
  rw [← h,Measure.real,ENNReal.ofReal_toReal hs]

private lemma mass_formula {A B C : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤)
    {u v k : ℝ} (la : volume.real (A ∩ Iic u) = k)
    (lb : volume.real (B ∩ Iic v) = volume.real B-k) :
    volume (cover A B C u v) =
      ENNReal.ofReal (volume.real A-k) * ENNReal.ofReal (volume.real B-k) +
      ENNReal.ofReal k * volume C := by
  have rb := cut_right fb lb
  rw [sub_sub_cancel] at rb
  have hA := finite_volume (measure_ne_top_of_subset inter_subset_left fa) la
  have hB := finite_volume (measure_ne_top_of_subset inter_subset_left fb) rb
  rw [cover_volume ha hb hc u v (hA.trans hB.symm),
    finite_volume (measure_ne_top_of_subset inter_subset_left fa) (cut_right fa la),
    finite_volume (measure_ne_top_of_subset inter_subset_left fb) lb, hA]

private lemma center_size {A : Set ℝ} (fa : volume A ≠ ⊤) :
    volume (center (volume.real A)) = volume A := by
  rw [center, Real.volume_Ioo, show volume.real A/2 - -(volume.real A/2) = volume.real A by ring,
    Measure.real, ENNReal.ofReal_toReal fa]

private lemma center_cut {a k : ℝ} (hk : 0 < k) (hka : k < a) :
    volume.real (center a ∩ Iic (-(a/2)+k)) = k := by
  have eq : center a ∩ Iic (-(a/2)+k) = Ioc (-(a/2)) (-(a/2)+k) := by
    ext x
    simp only [center,mem_inter_iff,mem_Ioo,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
  rw [eq,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hk.le]

/-- With centered intervals the inner rectangle and the two chosen
strips lie entirely inside the solution set. -/
private lemma center_cover {a b c k : ℝ} (balance : 2*k = a+b-c) :
    cover (center a) (center b) (center c) (-(a/2)+k) (-(b/2)+(b-k)) ⊆
      sums (center a) (center b) (center c) := by
  rintro ⟨x,y⟩ hp
  simp only [cover,leftStrip,rightStrip,center,mem_union,mem_prod,mem_inter_iff,
    mem_setOf_eq,mem_Ioo,mem_Iic,mem_Ioi] at hp
  simp only [sums,center,mem_setOf_eq,mem_Ioo]
  rcases hp with ⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  · exact ⟨h₁,h₃,by linarith [h₃.1],by linarith [h₁.2]⟩
  · exact ⟨h₁,⟨by linarith [h₃.1],by linarith [h₁.1]⟩,h₃⟩
  · exact ⟨⟨by linarith [h₁.2],by linarith [h₃.2]⟩,h₁,h₃⟩

private lemma middle_case {A B C : Set ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤)
    {k : ℝ} (hk : 0 < k) (hka : k < volume.real A) (hkb : k < volume.real B)
    (balance : 2*k = volume.real A + volume.real B - volume.real C) :
    volume (sums A B C) ≤
      volume (sums (center (volume.real A)) (center (volume.real B)) (center (volume.real C))) := by
  obtain ⟨x,hx⟩ := quantile fa hk hka
  obtain ⟨y,hy⟩ := quantile fb (sub_pos.mpr hkb) (sub_lt_self _ hk)
  have hA : MeasurableSet (center (volume.real A)) := measurableSet_Ioo
  have hB : MeasurableSet (center (volume.real B)) := measurableSet_Ioo
  have hC : MeasurableSet (center (volume.real C)) := measurableSet_Ioo
  have fA : volume (center (volume.real A)) ≠ ⊤ := (center_size fa).trans_ne fa
  have fB : volume (center (volume.real B)) ≠ ⊤ := (center_size fb).trans_ne fb
  have rA : volume.real (center (volume.real A)) = volume.real A :=
    congrArg ENNReal.toReal (center_size fa)
  have rB : volume.real (center (volume.real B)) = volume.real B :=
    congrArg ENNReal.toReal (center_size fb)
  have hx' := center_cut hk hka
  have hy' := center_cut (sub_pos.mpr hkb) (sub_lt_self _ hk)
  have lower := mass_formula hA hB hC fA fB hx'
    (v := -(volume.real B/2)+(volume.real B-k)) (by rw [rB]; exact hy')
  rw [rA,rB,center_size fc] at lower
  exact (measure_mono (sums_subset A B C x y)).trans
    (((mass_formula ha hb hc fa fb hx hy).trans lower.symm).le.trans
      (measure_mono (center_cover balance)))

private lemma all_pairs {a b c : ℝ} (h : a+b ≤ c) :
    center a ×ˢ center b ⊆ sums (center a) (center b) (center c) := by
  rintro ⟨x,y⟩ hp
  simp only [sums,center,mem_setOf_eq,mem_prod,mem_Ioo] at hp ⊢
  exact ⟨hp.1,hp.2,by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩

private lemma all_left {a b c : ℝ} (h : a+c ≤ b) :
    leftStrip (center a) (center c) ⊆ sums (center a) (center b) (center c) := by
  rintro ⟨x,y⟩ hp
  simp only [sums,leftStrip,center,mem_setOf_eq,mem_Ioo] at hp ⊢
  exact ⟨hp.1,⟨by linarith [hp.1.2,hp.2.1],by linarith [hp.1.1,hp.2.2]⟩,hp.2⟩

private lemma all_right {a b c : ℝ} (h : b+c ≤ a) :
    rightStrip (center b) (center c) ⊆ sums (center a) (center b) (center c) := by
  rintro ⟨x,y⟩ hp
  simp only [sums,rightStrip,center,mem_setOf_eq,mem_Ioo] at hp ⊢
  exact ⟨⟨by linarith [hp.1.2,hp.2.1],by linarith [hp.1.1,hp.2.2]⟩,hp.1,hp.2⟩

end RowProof
open RowProof

/-- The one-dimensional Riesz rearrangement inequality for sets.
If one length dominates, the smaller two roles give the sharp bound.
Otherwise the balanced cut is strictly interior in both inputs. -/
theorem oneRiesz {A B C : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    volume (sums A B C) ≤
      volume (sums (center (volume.real A)) (center (volume.real B)) (center (volume.real C))) := by
  have ma : MeasurableSet (center (volume.real A)) := measurableSet_Ioo
  have mb : MeasurableSet (center (volume.real B)) := measurableSet_Ioo
  have mc : MeasurableSet (center (volume.real C)) := measurableSet_Ioo
  by_cases bigC : volume.real A + volume.real B ≤ volume.real C
  · have sub : sums A B C ⊆ A ×ˢ B := fun _ hp => ⟨hp.1,hp.2.1⟩
    refine (measure_mono sub).trans (le_trans ?_ (measure_mono (all_pairs bigC)))
    rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,center_size fa,center_size fb]
  by_cases bigB : volume.real A + volume.real C ≤ volume.real B
  · have sub : sums A B C ⊆ leftStrip A C := fun _ hp => ⟨hp.1,hp.2.2⟩
    refine (measure_mono sub).trans (le_trans ?_ (measure_mono (all_left bigB)))
    rw [left_volume ha hc,left_volume ma mc,center_size fa,center_size fc]
  by_cases bigA : volume.real B + volume.real C ≤ volume.real A
  · have sub : sums A B C ⊆ rightStrip B C := fun _ hp => ⟨hp.2.1,hp.2.2⟩
    refine (measure_mono sub).trans (le_trans ?_ (measure_mono (all_right bigA)))
    rw [right_volume hb hc,right_volume mb mc,center_size fb,center_size fc]
  exact middle_case ha hb hc fa fb fc
    (k := (volume.real A + volume.real B - volume.real C)/2)
    (by linarith) (by linarith) (by linarith) (by ring)

#print axioms oneRiesz
end Steiner
