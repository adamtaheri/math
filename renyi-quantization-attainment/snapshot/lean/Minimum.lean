import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
open MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace Solid
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
end Solid

open Solid
namespace Flat
def vol (k : ℕ) (r : ℝ) := (volume : Measure (E k)).real (Metric.ball 0 r)
lemma vol_center {k : ℕ} (v : E k) (r : ℝ) :
    volume.real (Metric.ball v r) = vol k r :=
  Measure.addHaar_real_ball_center volume v r

lemma vol_scale (k : ℕ) {r : ℝ} (hr : 0 < r) :
    vol k r = vol k 1 * r^k := by
  unfold vol
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm,measureReal_def]

end Flat
open Flat
namespace Quant
lemma unit_pos (k : ℕ) : 0 < vol k 1 := by
  unfold vol
  exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.mpr zero_lt_one)) measure_ball_lt_top.ne

end Quant
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

def costs (μ : Measure (E d)) (p q R : ℝ) : Set ℝ :=
  {z | ∃ g : E d → E d, Measurable g ∧ (range g).Countable ∧
    Integrable (fun x => dist x (g x) ^ p) μ ∧
    -log (∑' y, (μ.real {x | g x = y})^q)/(q-1) ≤ R ∧
    z = ∫ x, dist x (g x) ^ p ∂μ}

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

/-- The series runs over actual output points, even if the range is countably infinite. -/
lemma atom_sum [IsProbabilityMeasure μ] {g : E d → E d}
    (hg : Measurable g) (hq : 1 < q) :
    Summable (fun y => (μ.real {x | g x = y})^q) := by
  refine summable_of_sum_le (fun _ => Real.rpow_nonneg measureReal_nonneg _) (c:=1) ?_
  intro s
  have hd : (s : Set (E d)).PairwiseDisjoint (fun y => {x | g x = y}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hx hy => hij ((show g x = i from hx).symm.trans hy)
  have hm (y : E d) : MeasurableSet {x | g x = y} := measurableSet_eq_fun hg measurable_const
  refine le_trans (b := ∑ y ∈ s, μ.real {x | g x = y}) ?_ ?_
  · exact Finset.sum_le_sum fun _ _ =>
      Real.rpow_le_self_of_le_one measureReal_nonneg measureReal_le_one hq.le
  rw [← measureReal_biUnion_finset hd (fun y _ => hm y)]
  exact measureReal_le_one

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

/-- Output entropy for countable-image quantizers has no log-zero or
nonsummable power series exceptions. -/
theorem output_sum [IsProbabilityMeasure μ] {g : E d → E d}
    (hg : Measurable g) (hc : (range g).Countable) (hq : 1 < q) :
    Summable (fun y => (μ.real {x | g x = y})^q) ∧ 0 < ∑' y, (μ.real {x | g x = y})^q := by
  have hs := atom_sum (μ:=μ) hg hq
  refine ⟨hs,?_⟩
  letI := hc.to_subtype
  have hset : (⋃ y : range g, {x | g x = y.val}) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⟨g x,mem_range_self x⟩,rfl⟩
  have hmu : μ (⋃ y : range g, {x | g x = y.val}) ≠ 0 := by
    rw [hset,measure_univ]
    exact one_ne_zero
  obtain ⟨y,hy⟩ := exists_measure_pos_of_not_measure_iUnion_null hmu
  have hp : 0 < μ.real {x | g x = y.val} := ENNReal.toReal_pos hy.ne' (measure_ne_top μ _)
  exact (Real.rpow_pos_of_pos hp q).trans_le
    (hs.le_tsum y.val (fun _ _ => Real.rpow_nonneg measureReal_nonneg _))

end BallLaw
end
end

section
open scoped ENNReal
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

/-- Differentiate volume with respect to the source, in this order. -/
lemma local_lower [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂μ, ∃ L : ℝ, 0 < L ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), L*t^d ≤ μ.real (Metric.closedBall w t) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ,
    Measure.rnDeriv_lt_top volume μ] with w hw hfin
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hfin.ne
  have hn' : 0 < (n:ℝ) := by
    exact_mod_cast (show (0:ℝ≥0∞) < (n:ℝ≥0∞) from bot_le.trans_lt hn)
  refine ⟨vol d 1/n,div_pos (unit_pos _) hn',?_⟩
  filter_upwards [hw.eventually_lt_const hn, self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have hpos : volume (Metric.closedBall w t) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr ht0))
      (measure_mono Metric.ball_subset_closedBall))
  have hlt := (ENNReal.div_lt_iff (Or.inr hpos) (Or.inl (measure_ne_top μ _))).mp ht
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _))
    ((measure_mono Metric.ball_subset_closedBall).trans hlt.le)
  rw [← measureReal_def,vol_center,vol_scale _ ht0,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ← measureReal_def] at hle
  rw [div_mul_eq_mul_div,div_le_iff₀' hn']
  exact hle

lemma gain_small {L C : ℝ} (hd : 1 ≤ d) (hq : 1 < q) (hq' : q < 1+p/d)
    (hL : 0 < L) (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : ℝ, L*t^d ≤ z → z * t^p < C*z^q := by
  have ha : 0 < q-1 := sub_pos.mpr hq
  have hd' : 0 < (d:ℝ) := by positivity
  let c := p - d * (q-1)
  have hc : 0 < c := sub_pos.mpr ((lt_div_iff₀' hd').mp (by linarith only [hq']))
  have h₂ : Tendsto (fun t : ℝ => t^c) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t^c) :=
      continuous_id.rpow_const (fun _ => Or.inr hc.le)
    simpa [Real.zero_rpow hc.ne'] using
      (hh.continuousWithinAt (s:=Ioi (0 : ℝ)) (x:=0)).tendsto
  filter_upwards [h₂.eventually_lt_const (show 0 < C * L^(q-1) by positivity),
    self_mem_nhdsWithin] with t hs ht'
  have ht : 0 < t := ht'
  intro z hz
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hpow : t^p < C*z^(q-1) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hz ha.le) hC.le)
    rw [Real.mul_rpow hL.le (pow_nonneg ht.le _), ← Real.rpow_natCast_mul ht.le, ← mul_assoc,
      show p = c + d * (q-1) from (sub_add_cancel _ _).symm, Real.rpow_add ht]
    exact mul_lt_mul_of_pos_right hs (by positivity)
  apply (mul_lt_mul_of_pos_left hpow hz').trans_eq
  nth_rw 2 [show q = q-1+1 by ring]
  rw [Real.rpow_add hz', Real.rpow_one]
  ring


end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

theorem small_pay {u z : ℝ} (hu : u ≤ 1) (hz : 0 < z) (hzu : z < u)
    (hq : 1 < q) :
    0 < z^q/q ∧ z^q/q ≤ z ∧ u^q ≤ (u-z^q/q)^q + z^q := by
  have hqp := zero_lt_one.trans hq
  have hzq := Real.rpow_pos_of_pos hz q
  have hδ := div_pos hzq hqp
  have hs : z^q/q ≤ z := by
    rw [div_le_iff₀ hqp]
    calc
      _ ≤ z^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hz (hzu.le.trans hu) hq.le
      _ = z := Real.rpow_one _
      _ ≤ _ := le_mul_of_one_le_right hz.le hq.le
  refine ⟨hδ,hs,?_⟩
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^q) (q*x^(q-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hq.le)
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (fun t : ℝ => t^q) (sub_lt_self u hδ)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  rw [(hd y).deriv,sub_sub_cancel] at he
  have h0 := (sub_pos.mpr (hs.trans_lt hzu)).trans hy.1
  have h1 := Real.rpow_le_one h0.le (hy.2.le.trans hu) (sub_nonneg.mpr hq.le)
  have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hqp.le h1) hδ.le
  rw [mul_div_cancel₀ _ hqp.ne'] at hh
  linarith only [hh,(eq_div_iff hδ.ne').mp he]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}

def price (p : ℝ) (y : E d) (ν : Measure (E d)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (dist x y ^ p) ∂ν

def total (p : ℝ) (F : ℕ → Measure (E d)) (v : ℕ → E d) : ℝ≥0∞ :=
  ∑' i, price p (v i) (F i)

def score (q : ℝ) (F : ℕ → Measure (E d)) : ℝ≥0∞ :=
  ∑' i, (F i univ)^q

def level (q R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-((q-1)*R)))

def Allowed (μ : Measure (E d)) (q R : ℝ) (F : ℕ → Measure (E d)) : Prop :=
  Measure.sum F ≤ μ ∧ level q R ≤ score q F

def Wins (μ : Measure (E d)) (p q R : ℝ) (F : ℕ → Measure (E d)) (v : ℕ → E d) : Prop :=
  Allowed μ q R F ∧ total p F v ≠ ⊤ ∧
  ∀ G : ℕ → Measure (E d), ∀ w : ℕ → E d, Allowed μ q R G → total p F v ≤ total p G w

lemma le_whole (F : ℕ → Measure (E d)) (i : ℕ) : F i ≤ Measure.sum F := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.sum_apply _ hS]
  exact ENNReal.summable.le_tsum i (fun _ _ => bot_le)

lemma price_add (p : ℝ) (y : E d) (ν ρ : Measure (E d)) :
    price p y (ν+ρ) = price p y ν + price p y ρ := by
  exact lintegral_add_measure _ _ _

lemma price_scale (p : ℝ) (y : E d) (ν : Measure (E d)) (a : ℝ≥0∞) :
    price p y (a • ν) = a * price p y ν := by
  exact lintegral_smul_measure _ _

lemma price_le (p : ℝ) (F : ℕ → Measure (E d)) (v : ℕ → E d) (i : ℕ) :
    price p (v i) (F i) ≤ total p F v := ENNReal.summable.le_tsum i (fun _ _ => bot_le)
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable {ι : Type} {U : Ultrafilter ι}

lemma ulim {X : Type} [TopologicalSpace X] [CompactSpace X]
    (u : Ultrafilter ι) (a : ι → X) :
    Tendsto a (u : Filter ι) (𝓝 (u.map a).lim) := by
  rw [Tendsto,← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

lemma sum_lower {a : ι → ℕ → ℝ≥0∞} {x : ℕ → ℝ≥0∞} {b : ι → ℝ≥0∞} {y : ℝ≥0∞}
    (ha : ∀ i, Tendsto (fun n => a n i) (U : Filter ι) (𝓝 (x i)))
    (hb : Tendsto b (U : Filter ι) (𝓝 y))
    (hle : ∀ᶠ n in (U : Filter ι), ∑' i, a n i ≤ b n) :
    ∑' i, x i ≤ y := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  refine le_of_tendsto_of_tendsto (tendsto_finset_sum s (fun i _ => ha i)) hb ?_
  filter_upwards [hle] with n hn
  exact (ENNReal.sum_le_tsum s).trans hn

lemma sum_dom {a : ι → ℕ → ℝ≥0∞} {x g : ℕ → ℝ≥0∞} {y : ℝ≥0∞}
    (ha : ∀ i, Tendsto (fun n => a n i) (U : Filter ι) (𝓝 (x i)))
    (hb : Tendsto (fun n => ∑' i, a n i) (U : Filter ι) (𝓝 y))
    (hg : (∑' i, g i) ≠ ⊤)
    (hle : ∀ᶠ n in (U : Filter ι), ∀ i, a n i ≤ g i) :
    ∑' i, x i = y := by
  refine le_antisymm (sum_lower ha hb (Eventually.of_forall fun _ => le_rfl)) ?_
  let c := fun n i => g i - a n i
  let z := fun i => (U.map (fun n => c n i)).lim
  have hz (i : ℕ) : Tendsto (fun n => c n i) (U : Filter ι) (𝓝 (z i)) := ulim _ _
  have he (i : ℕ) : x i + z i = g i := by
    refine tendsto_nhds_unique ((ha i).add (hz i)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hle] with n hn
    exact (add_tsub_cancel_of_le (hn i)).symm
  have he' : (∑' i, x i) + ∑' i, z i = ∑' i, g i := by
    rw [← ENNReal.tsum_add]; simp_rw [he]
  have hfin : (∑' i, z i) ≠ ⊤ := by
    rw [← he'] at hg
    exact (ENNReal.add_ne_top.mp hg).2
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [he',ENNReal.tsum_eq_iSup_sum (f:=z),ENNReal.add_iSup]
  apply iSup_le
  intro S
  refine le_of_tendsto (hb.add (tendsto_finset_sum S (fun i _ => hz i))) ?_
  filter_upwards [hle] with n hn
  refine le_trans (add_le_add_left (ENNReal.sum_le_tsum (f:=c n) S) _) ?_
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun i => (add_tsub_cancel_of_le (hn i)).le

def Settles (U : Ultrafilter ι) (a : ι → Measure (E d)) (ρ : Measure (E d)) :=
  ∀ S, MeasurableSet S → Tendsto (fun n => a n S) (U : Filter ι) (𝓝 (ρ S))

/-- Domination by a common finite measure precludes merely finitely additive limits. -/
theorem measure_limit [IsFiniteMeasure μ] {a : ι → Measure (E d)}
    (hle : ∀ᶠ n in (U : Filter ι), a n ≤ μ) :
    ∃ ν : Measure (E d), Settles U a ν := by
  let m (S : Set (E d)) (_ : MeasurableSet S) := (U.map (fun n => a n S)).lim
  have hm (S : Set (E d)) (hS : MeasurableSet S) :
      Tendsto (fun n => a n S) (U : Filter ι) (𝓝 (m S hS)) := ulim _ _
  have h0 : m ∅ MeasurableSet.empty = 0 := by
    exact tendsto_nhds_unique (hm ∅ MeasurableSet.empty) (by simp)
  have hadd : ∀ ⦃f : ℕ → Set (E d)⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i) := by
    intro f h hdis
    have hg : (∑' i, μ (f i)) ≠ ⊤ := by
      rw [← measure_iUnion hdis h]; exact measure_ne_top _ _
    have hb := hm (⋃ i, f i) (MeasurableSet.iUnion h)
    simp_rw [measure_iUnion hdis h] at hb
    refine (sum_dom (a:=fun n i => a n (f i)) (fun i => hm _ (h i)) hb hg ?_).symm
    filter_upwards [hle] with n hn
    exact fun _ => hn _
  refine ⟨Measure.ofMeasurable m h0 hadd,fun s hs => ?_⟩
  rw [Measure.ofMeasurable_apply _ hs]
  exact hm s hs

theorem rows_limit [IsFiniteMeasure μ] {a : ι → ℕ → Measure (E d)}
    (hle : ∀ᶠ n in (U : Filter ι), Measure.sum (a n) ≤ μ) :
    ∃ F : ℕ → Measure (E d), Measure.sum F ≤ μ ∧
      ∀ i, Settles U (fun n => a n i) (F i) := by
  have hh (i : ℕ) := measure_limit (μ:=μ) (a:=fun n => a n i)
    (hle.mono fun n hn => (le_whole _ i).trans hn)
  choose F hF using hh
  refine ⟨F,Measure.le_iff.mpr fun S hS => ?_,hF⟩
  rw [Measure.sum_apply _ hS]
  refine sum_lower (a:=fun n i => a n i S) (fun i => hF i S hS) tendsto_const_nhds ?_
  filter_upwards [hle] with n hn
  rw [← Measure.sum_apply _ hS]
  exact hn S
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable {ι : Type} {U : Ultrafilter ι} {a : ι → Measure (E d)}

lemma Settles.lower (ha : Settles U a ν) {f : E d → ℝ≥0∞} (hf : Measurable f)
    {b : ι → ℝ≥0∞} {y : ℝ≥0∞} (hb : Tendsto b (U : Filter ι) (𝓝 y))
    (hle : ∀ᶠ n in (U : Filter ι), (∫⁻ x, f x ∂a n) ≤ b n) :
    (∫⁻ x, f x ∂ν) ≤ y := by
  rw [lintegral_eq_iSup_eapprox_lintegral hf]
  apply iSup_le
  intro m
  let g := SimpleFunc.eapprox f m
  have hlim : Tendsto (fun n => g.lintegral (a n)) (U : Filter ι) (𝓝 (g.lintegral ν)) := by
    unfold SimpleFunc.lintegral
    apply tendsto_finset_sum
    intro z hz
    have hn : z ≠ ⊤ := by
      obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp hz
      exact (SimpleFunc.eapprox_lt_top f m x).ne
    exact ENNReal.Tendsto.const_mul (ha _ (g.measurableSet_fiber z)) (Or.inr hn)
  refine le_of_tendsto_of_tendsto hlim hb ?_
  filter_upwards [hle] with n hn
  rw [lintegral_eq_iSup_eapprox_lintegral hf] at hn
  exact (le_iSup (fun m => (SimpleFunc.eapprox f m).lintegral (a n)) m).trans hn

theorem Settles.price (ha : Settles U a ν) (hp : 0 < p) {w : ι → E d} {v : E d}
    (hw : Tendsto w (U : Filter ι) (𝓝 v))
    {b : ι → ℝ≥0∞} {y : ℝ≥0∞} (hb : Tendsto b (U : Filter ι) (𝓝 y))
    (hle : ∀ᶠ n in (U : Filter ι), Attain.price p (w n) (a n) ≤ b n) :
    Attain.price p v ν ≤ y := by
  let f (m : ℕ) (x : E d) := ENNReal.ofReal ((max (dist x v - 1/((m:ℝ)+1)) 0)^p)
  have hf (m : ℕ) : Measurable (f m) := by unfold f; fun_prop
  have hlim (x : E d) :
      liminf (fun m => f m x) atTop = ENNReal.ofReal (dist x v ^ p) := by
    have hx := ((tendsto_const_nhds (x:=dist x v)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).max (tendsto_const_nhds (x:=0))
    rw [sub_zero,max_eq_left dist_nonneg] at hx
    exact (ENNReal.tendsto_ofReal (hx.rpow_const (Or.inr hp.le))).liminf_eq
  unfold Attain.price
  simp_rw [← hlim]
  refine (lintegral_liminf_le hf).trans (liminf_le_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun m => ?_)))
  refine ha.lower (hf m) hb ?_
  filter_upwards [hle,hw.eventually (Metric.ball_mem_nhds v
    (show 0 < 1/((m:ℝ)+1) by positivity))] with n hn he
  refine le_trans (lintegral_mono fun x => ?_) hn
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (le_max_right _ _) _ hp.le
  exact max_le (sub_le_iff_le_add.mpr ((dist_triangle x (w n) v).trans
    (add_le_add_left (Metric.mem_ball.mp he).le _))) dist_nonneg
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable {ι : Type} {U : Ultrafilter ι} {a : ι → Measure (E d)}

/-- A row with nonzero limiting mass and bounded limiting cost cannot escape. -/
theorem Settles.center (ha : Settles U a ν) (hp : 0 < p) (w : ι → E d)
    {y : ℝ≥0∞} (hb : Tendsto (fun n => Attain.price p (w n) (a n)) (U : Filter ι) (𝓝 y)) :
    ∃ v : E d, Attain.price p v ν ≤ y := by
  by_cases hy : y = ⊤
  · exact ⟨0,hy ▸ le_top⟩
  by_cases hν : ν = 0
  · exact ⟨0,by simp [hν, Attain.price]⟩
  by_cases he : ∃ L : ℝ, ∀ᶠ n in (U : Filter ι), w n ∈ Metric.closedBall 0 L
  · obtain ⟨L,hL⟩ := he
    obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0 : E d) L).ultrafilter_le_nhds
      (U.map w) (by rw [Ultrafilter.coe_map,le_principal_iff]; exact hL)
    exact ⟨v,ha.price hp (w:=w) (by rw [Tendsto,← Ultrafilter.coe_map]; exact hv) hb
      (Eventually.of_forall fun _ => le_rfl)⟩
  have hh : ∃ m : ℕ, ν (Metric.closedBall 0 m) ≠ 0 := by
    by_contra! h
    apply hν
    rw [← Measure.measure_univ_eq_zero, ← Metric.iUnion_closedBall_nat (0 : E d)]
    exact measure_iUnion_null_iff.mpr h
  obtain ⟨m,hm⟩ := hh
  let B := Metric.closedBall (0 : E d) m
  have hB : MeasurableSet B := measurableSet_closedBall
  have hs := ENNReal.Tendsto.mul_const (b:=ν B)
    (ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hp)) (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_mul hm] at hs
  exfalso
  apply hy
  apply top_unique
  refine le_of_tendsto hs ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (ha B hB)
    (Or.inr ENNReal.ofReal_ne_top)) hb ?_
  have hout : ∀ᶠ n in (U : Filter ι), w n ∉ Metric.closedBall 0 (t + m) :=
    Ultrafilter.eventually_not.mpr (fun h => he ⟨_,h⟩)
  filter_upwards [hout] with n hn
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' hB ?_) (setLIntegral_le_lintegral B _)
  intro x hx
  have h1 := Metric.mem_closedBall.mp hx
  have h2 := lt_of_not_ge (mt Metric.mem_closedBall.mpr hn)
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow ht.le _ hp.le
  rw [dist_comm x]
  linarith [dist_triangle (w n) x 0]
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable {ι : Type} {U : Ultrafilter ι} {a : ι → Measure (E d)}

theorem total_bound (hp : 0 < p) {a : ι → ℕ → Measure (E d)} (w : ι → ℕ → E d)
    (ha : ∀ i, Settles U (fun n => a n i) (F i))
    {b : ι → ℝ≥0∞} {y : ℝ≥0∞} (hb : Tendsto b (U : Filter ι) (𝓝 y))
    (hle : ∀ᶠ n in (U : Filter ι), total p (a n) (w n) ≤ b n) :
    ∃ z : ℕ → E d, total p F z ≤ y := by
  have ht (i : ℕ) := ulim U (fun n => price p (w n i) (a n i))
  have hc (i : ℕ) := (ha i).center hp (fun n => w n i) (ht i)
  choose z hz using hc
  exact ⟨z, (ENNReal.tsum_le_tsum hz).trans
    (sum_lower (a:=fun n i => price p (w n i) (a n i)) ht hb hle)⟩

theorem fixed_bound (hp : 0 < p) {a : ι → ℕ → Measure (E d)}
    (ha : ∀ i, Settles U (fun n => a n i) (F i)) {y : ℝ≥0∞}
    (hle : ∀ᶠ n in (U : Filter ι), total p (a n) v ≤ y) :
    total p F v ≤ y := by
  have ht (i : ℕ) := ulim U (fun n => price p (v i) (a n i))
  have hc (i : ℕ) := (ha i).price hp (w:=fun _ => v i) tendsto_const_nhds (ht i)
    (Eventually.of_forall fun _ => le_rfl)
  exact (ENNReal.tsum_le_tsum hc).trans (sum_lower
    (a:=fun n i => price p (v i) (a n i)) ht tendsto_const_nhds hle)
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable {ι : Type} {U : Ultrafilter ι} {a : ι → Measure (E d)}

lemma summable_bound (hq : 1 < q) :
    (∑' i : ℕ, (((i:ℝ≥0∞)+1)⁻¹)^q) ≠ ⊤ := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hq)
  have ht := (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
  have he (i : ℕ) : (((i:ℝ≥0∞)+1)⁻¹)^q =
      ENNReal.ofReal (1 / ((↑(i+1):ℝ)^q)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ENNReal.ofReal_natCast,Nat.cast_add,Nat.cast_one, ENNReal.inv_rpow]
  simp_rw [he]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht.le

theorem score_bound (hq : 1 < q) {b : ι → ℕ → Measure (E d)}
    (hb : ∀ i, Settles U (fun n => b n i) (F i))
    (hle : ∀ᶠ n in (U : Filter ι), level q R ≤ score q (b n) ∧
      ∀ i : ℕ, b n i univ ≤ ((i:ℝ≥0∞)+1)⁻¹) :
    level q R ≤ score q F := by
  have ht := ulim U (fun n => score q (b n))
  unfold score
  rw [sum_dom (a:=fun n i => (b n i univ)^q)
    (fun i => (ENNReal.continuous_rpow_const.tendsto _).comp (hb i _ MeasurableSet.univ))
    ht (summable_bound hq) (hle.mono fun n hn i => ENNReal.rpow_le_rpow (hn.2 i) (by linarith))]
  exact ge_of_tendsto ht (hle.mono fun _ hn => hn.1)
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain

/- Order positive slots by decreasing mass, resolving ties by the original slot.
The use of an injection leaves room for zero padding even when the positive
and zero parts are both infinite. -/
private def priorSlots (m : ℕ → ℝ≥0∞) (i : ℕ) : Set ℕ :=
  { j | m i < m j ∨ (m i = m j ∧ j < i) }

private lemma priorSlots_mono {m : ℕ → ℝ≥0∞} {i j : ℕ} (h : i ∈ priorSlots m j) :
    priorSlots m i ⊂ priorSlots m j := by
  constructor
  · intro k hk
    rcases h with h | ⟨h, hij⟩ <;> rcases hk with hk | ⟨hk, hki⟩
    · exact Or.inl (h.trans hk)
    · exact Or.inl (h.trans_le hk.le)
    · exact Or.inl (h.le.trans_lt hk)
    · exact Or.inr ⟨h.trans hk, hki.trans hij⟩
  · intro hji
    have hmem := hji h
    simp [priorSlots] at hmem

private lemma priorSlots_subset (m : ℕ → ℝ≥0∞) (i : ℕ) :
    insert i (priorSlots m i) ⊆ {j | m i ≤ m j} := by
  intro j hj
  change m i ≤ m j
  rcases hj with rfl | h | ⟨h, _⟩
  · exact le_rfl
  · exact h.le
  · exact h.le

private lemma rank_slots {m : ℕ → ℝ≥0∞} (hm : ∑' i, m i ≤ 1) :
    ∃ r : {i // m i ≠ 0} → ℕ, Function.Injective r ∧
      ∀ i, m i.val ≤ ((r i : ℝ≥0∞) + 1)⁻¹ := by
  let r : {i // m i ≠ 0} → ℕ := fun i => (priorSlots m i).ncard
  have hfin (i : {i // m i ≠ 0}) : (priorSlots m i).Finite := by
    have h := ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hm) i.property
    exact h.subset ((subset_insert _ _).trans (priorSlots_subset _ _))
  have hlt (i j : {i // m i ≠ 0}) (h : i.val ∈ priorSlots m j.val) : r i < r j :=
    Set.ncard_lt_ncard (priorSlots_mono h) (hfin j)
  refine ⟨r, ?_, ?_⟩
  · intro i j heq
    apply Subtype.ext
    rcases lt_trichotomy (m i) (m j) with h | h | h
    · exact False.elim ((hlt j i (Or.inl h)).ne heq.symm)
    · rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact False.elim ((hlt i j (Or.inr ⟨h.symm, hij⟩)).ne heq)
      · exact hij
      · exact False.elim ((hlt j i (Or.inr ⟨h, hij⟩)).ne heq.symm)
    · exact False.elim ((hlt i j (Or.inl h)).ne heq)
  · intro i
    obtain ⟨hf, hcard⟩ := ENNReal.finset_card_const_le_le_of_tsum_le ENNReal.one_ne_top hm i.property
    have hb : r i + 1 ≤ hf.toFinset.card := by
      have h := Set.ncard_le_ncard (priorSlots_subset m i.val) hf
      rw [Set.ncard_insert_of_notMem (by simp [priorSlots]) (hfin i),
        Set.ncard_eq_toFinset_card _ hf] at h
      exact h
    have hc : (r i : ℝ≥0∞) + 1 ≤ 1 / m i.val :=
      le_trans (by exact_mod_cast hb : (r i : ℝ≥0∞) + 1 ≤ hf.toFinset.card) hcard
    rw [one_div] at hc
    exact (inv_inv (m i.val)) ▸ ENNReal.inv_le_inv.mpr hc

/-- Reindex the positive columns of a feasible allocation with a uniform
coordinate bound. This preserves both the score and the cost. -/
private lemma sort_plan_preserving {d : ℕ} {p q R : ℝ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {F : ℕ → Measure (E d)} {v : ℕ → E d} (hq : 1 < q) (h : Allowed μ q R F) :
    ∃ (G : ℕ → Measure (E d)) (w : ℕ → E d), Allowed μ q R G ∧
      total p G w ≤ total p F v ∧ (∀ i : ℕ, G i Set.univ ≤ ((i : ℝ≥0∞) + 1)⁻¹) ∧
      ∀ T : E d → E d, (∀ i, ∀ᵐ x ∂F i, T x = v i) → ∀ i, ∀ᵐ x ∂G i, T x = w i := by
  let m : ℕ → ℝ≥0∞ := fun i => F i univ
  have hm : ∑' i, m i ≤ 1 := by
    have hbound := Measure.le_iff.mp h.1 univ MeasurableSet.univ
    rw [Measure.sum_apply _ MeasurableSet.univ, measure_univ] at hbound
    exact hbound
  obtain ⟨r, hr, hrb⟩ := rank_slots hm
  let G := Function.extend r (fun i => F i.val) (fun _ => 0)
  let w := Function.extend r (fun i => v i.val) (fun _ => 0)
  have empty (i : ℕ) (hi : i ∉ range r) : G i = 0 := Function.extend_apply' _ _ i hi
  have balance (t : E d → Measure (E d) → ℝ≥0∞) (h0 : ∀ y, t y 0 = 0) :
      ∑' i, t (w i) (G i) = ∑' i, t (v i) (F i) := by
    have h₁ : Function.support (fun i => t (w i) (G i)) ⊆ range r := by
      refine Function.support_subset_iff'.mpr fun i hi => ?_
      exact (congrArg (t (w i)) (empty i hi)).trans (h0 _)
    have h₂ : Function.support (fun i => t (v i) (F i)) ⊆
        range (Subtype.val : {i // m i ≠ 0} → ℕ) := by
      refine Function.support_subset_iff.mpr fun i hi => ⟨⟨i, ?_⟩, rfl⟩
      intro heu
      exact hi ((congrArg (t (v i)) (Measure.measure_univ_eq_zero.mp heu)).trans (h0 _))
    rw [← hr.tsum_eq h₁, ← Subtype.val_injective.tsum_eq h₂]
    exact tsum_congr fun i => by simp only [w, G, hr.extend_apply]
  refine ⟨G, w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine Measure.le_iff.mpr fun s hs => ?_
    have hb := Measure.le_iff.mp h.1 s hs
    rw [Measure.sum_apply _ hs] at hb ⊢
    exact le_trans (balance (fun _ ν => ν s) (fun _ => rfl)).le hb
  · have hs : score q G = score q F := balance (fun _ ν => (ν univ)^q)
      (fun _ => ENNReal.zero_rpow_of_pos (zero_lt_one.trans hq))
    exact h.2.trans hs.ge
  · exact (balance (price p) (fun _ => by simp [price])).le
  · intro i
    by_cases hi : i ∈ range r
    · obtain ⟨j, rfl⟩ := hi
      simp only [G, hr.extend_apply]
      exact hrb j
    · rw [empty i hi]
      exact bot_le
  · intro T ht i
    by_cases hi : i ∈ range r
    · obtain ⟨j, rfl⟩ := hi
      simp only [w, G, hr.extend_apply]
      exact ht j.val
    · simp [empty i hi]

lemma sort_plan {d : ℕ} {p q R : ℝ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {F : ℕ → Measure (E d)} {v : ℕ → E d} (hq : 1 < q) (h : Allowed μ q R F) :
    ∃ (G : ℕ → Measure (E d)) (w : ℕ → E d), Allowed μ q R G ∧
      total p G w ≤ total p F v ∧ ∀ i : ℕ, G i Set.univ ≤ ((i : ℝ≥0∞) + 1)⁻¹ := by
  obtain ⟨G,w,hg,he,hb,_⟩ := sort_plan_preserving (p:=p) (v:=v) hq h
  exact ⟨G,w,hg,he,hb⟩

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain

/-- One sufficiently large ball gives a finite-cost relaxed competitor.
This makes no assumption on moments, support or atoms of the source. -/
theorem witness {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ] {p q R : ℝ}
    (hp : 0 < p) (hq : 1 < q) (hR : 0 < R) :
    ∃ (F : ℕ → Measure (E d)) (v : ℕ → E d), Allowed μ q R F ∧ total p F v ≠ ⊤ := by
  have hl : level q R < 1 := by
    unfold level
    rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (sub_pos.mpr hq) hR)
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0 : E d) n) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have ht := tendsto_measure_iUnion_atTop (μ:=μ) hm
  rw [Metric.iUnion_closedBall_nat, measure_univ] at ht
  have ht' : Tendsto (fun n : ℕ => (μ (Metric.closedBall (0 : E d) n))^q) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.one_rpow] using
      (ENNReal.continuous_rpow_const (y:=q)).continuousAt.tendsto.comp ht
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds hl)).exists
  let B := Metric.closedBall (0 : E d) n
  let F := fun i : ℕ => if i = 0 then μ.restrict B else 0
  have hF : F 0 = μ.restrict B := if_pos rfl
  refine ⟨F, fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.sum_apply _ hS, tsum_eq_single 0 (fun i hi => by simp [F,hi]), hF]
    exact Measure.restrict_le_self S
  · have h0 : level q R ≤ (F 0 univ)^q := by
      rw [hF, Measure.restrict_apply_univ]
      exact hn.le
    exact h0.trans (ENNReal.summable.le_tsum 0 (fun _ _ => bot_le))
  · rw [total, tsum_eq_single 0 (fun i hi => by simp [F,hi,price]), hF, price]
    have hB : MeasurableSet B := measurableSet_closedBall
    have hbound : (∫⁻ x in B, ENNReal.ofReal (dist x (0 : E d) ^ p) ∂μ)
        ≤ ∫⁻ _ in B, ENNReal.ofReal ((n:ℝ)^p) ∂μ := by
      refine setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_rpow dist_nonneg (Metric.mem_closedBall.mp hx) hp.le
    rw [setLIntegral_const] at hbound
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbound

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}

variable [IsProbabilityMeasure μ]
/-- Countably many labeled submeasures. No atomlessness or moment condition
is needed for this relaxation, and any order strictly above one is allowed. -/
theorem relaxed (hp : 0 < p) (hq : 1 < q) (hR : 0 < R) :
    ∃ F v, Wins μ p q R F v := by
  let S := {t | ∃ (F : ℕ → Measure (E d)) (v : ℕ → E d), Allowed μ q R F ∧ total p F v = t}
  obtain ⟨A,a,hA,ha⟩ := witness (μ:=μ) hp hq hR
  have ht : total p A a ∈ S := ⟨A,a,hA,rfl⟩
  obtain ⟨b,_,hb,hmem⟩ := exists_seq_tendsto_sInf (S:=S) ⟨_,ht⟩ (OrderBot.bddBelow _)
  have hx (n : ℕ) : ∃ (G : ℕ → Measure (E d)) (w : ℕ → E d), Allowed μ q R G ∧
      total p G w ≤ b n ∧ ∀ i : ℕ, G i univ ≤ ((i:ℝ≥0∞)+1)⁻¹ := by
    obtain ⟨G,w,hg,he⟩ := hmem n
    rw [← he]
    exact sort_plan hq hg
  choose G w hg using hx
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨F,hf,hlim⟩ := rows_limit (U:=U) (a:=G) (μ:=μ)
    (Eventually.of_forall fun n => (hg n).1.1)
  have hs := score_bound (R:=R) hq hlim (Eventually.of_forall fun n =>
    ⟨(hg n).1.2,(hg n).2.2⟩)
  obtain ⟨v,hv⟩ := total_bound hp w hlim (hb.mono_left (Ultrafilter.of_le _))
    (Eventually.of_forall fun n => (hg n).2.1)
  exact ⟨F,v, ⟨hf,hs⟩,ne_top_of_le_ne_top ha (hv.trans (sInf_le ht)),
    fun B u hx => hv.trans (sInf_le (show total p B u ∈ S from ⟨B,u,hx,rfl⟩))⟩
end Attain
end
end

section
open Set
namespace Attain

/-- A compact Hausdorff space with separating real coordinates has a point
which is no nontrivial coordinatewise midpoint. No convexity is required. -/
theorem extreme_exists {X I : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hc : IsCompact K) (hne : K.Nonempty) (f : I → X → ℝ) (hf : ∀ i, ContinuousOn (f i) K)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, (∀ i, f i x = f i y) → x = y) :
    ∃ z ∈ K, ∀ x ∈ K, ∀ y ∈ K, (∀ i, f i x + f i y = f i z + f i z) → x = z := by
  let faces : Set (Set X) := {A | A ⊆ K ∧ IsClosed A ∧ A.Nonempty ∧
    ∀ z ∈ A, ∀ x ∈ K, ∀ y ∈ K, (∀ i, f i x + f i y = f i z + f i z) → x ∈ A ∧ y ∈ A}
  have hK : K ∈ faces := ⟨Subset.rfl, hc.isClosed, hne, fun _ _ _ hx _ hy _ => ⟨hx, hy⟩⟩
  obtain ⟨M, hMK, hM⟩ : ∃ M, M ⊆ K ∧ Minimal (· ∈ faces) M := by
    refine zorn_superset_nonempty faces ?_ K hK
    intro c hcF hcchain hcne
    haveI : Nonempty (↥c) := hcne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro A hA B hB
      rcases hcchain.total hA hB with hab | hba
      · exact ⟨A, hA, Subset.rfl, hab⟩
      · exact ⟨B, hB, hba, Subset.rfl⟩
    have hnon := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
      (fun _ h => (hcF h).2.2.1)
      (fun _ h => hc.of_isClosed_subset (hcF h).2.1 (hcF h).1)
      (fun _ h => (hcF h).2.1)
    obtain ⟨A, hA⟩ := hcne
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hA).trans (hcF hA).1,
      isClosed_sInter (fun _ h => (hcF h).2.1), hnon, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    intro z hz x hx y hy hxy
    have hxy' : ∀ B ∈ c, x ∈ B ∧ y ∈ B :=
      fun B hB => (hcF hB).2.2.2 z (mem_sInter.mp hz B hB) x hx y hy hxy
    exact ⟨mem_sInter.mpr fun B hB => (hxy' B hB).1,
      mem_sInter.mpr fun B hB => (hxy' B hB).2⟩
  obtain ⟨_, hclosed, ⟨z, hz⟩, hface⟩ := hM.prop
  refine ⟨z, hMK hz, ?_⟩
  intro x hx y hy hxy
  have hxM := (hface z hz x hx y hy hxy).1
  refine hsep x hx z (hMK hz) ?_
  intro i
  have hcont := (hf i).mono hMK
  obtain ⟨w, hw, hwmax⟩ := (hc.of_isClosed_subset hclosed hMK).exists_isMaxOn ⟨z, hz⟩ hcont
  let B := {u ∈ M | f i w ≤ f i u}
  have hB : B ∈ faces := by
    refine ⟨fun _ h => hMK h.1, hclosed.isClosed_le continuousOn_const hcont,
      ⟨w, hw, le_rfl⟩, ?_⟩
    intro u hu a ha b hb hab
    obtain ⟨haM, hbM⟩ := hface u hu.1 a ha b hb hab
    have hum : f i w ≤ f i u := hu.2
    have ham : f i a ≤ f i w := hwmax haM
    have hbm : f i b ≤ f i w := hwmax hbM
    exact ⟨⟨haM, by linarith only [hum, hbm, hab i]⟩,
      ⟨hbM, by linarith only [hum, ham, hab i]⟩⟩
  have hMB : M ⊆ B := hM.2 hB (fun _ h => h.1)
  exact le_antisymm ((hwmax hxM).trans (hMB hz).2) ((hwmax hz).trans (hMB hxM).2)

end Attain
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}

abbrev Test (d : ℕ) := ℕ × {S : Set (E d) // MeasurableSet S}

def view (F : ℕ → Measure (E d)) (s : Test d) := F s.1 s.2.val

theorem view_inj : Function.Injective (view (d:=d)) := by
  intro X Y he
  funext i
  apply Measure.ext
  intro S hS
  exact congrFun he (i,⟨S,hS⟩)

/-- Minimize for the frozen masses and sites, and choose an extreme minimizer. -/
theorem extreme_plan [IsProbabilityMeasure μ] (hp : 0 < p) (h : Wins μ p q R F v) :
    ∃ G : ℕ → Measure (E d), Wins μ p q R G v ∧
      ∀ X Y : ℕ → Measure (E d), Measure.sum X ≤ μ → Measure.sum Y ≤ μ →
      (∀ i, X i univ = G i univ) → (∀ i, Y i univ = G i univ) →
      total p X v ≤ total p G v → total p Y v ≤ total p G v → X + Y = G + G → X = G := by
  letI : TopologicalSpace (ℕ → Measure (E d)) := TopologicalSpace.induced view inferInstance
  have hem : Topology.IsEmbedding (view (d:=d)) := .induced view_inj
  letI : T2Space (ℕ → Measure (E d)) := hem.t2Space
  let K := {G : ℕ → Measure (E d) | Measure.sum G ≤ μ ∧
    (∀ i, G i univ = F i univ) ∧ total p G v ≤ total p F v}
  have hc : IsCompact K := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro U hU
    have hh : ∀ᶠ X in (U : Filter _), X ∈ K := le_principal_iff.mp hU
    obtain ⟨G,hG,hlim⟩ := rows_limit (μ:=μ) (a:=id) (hh.mono fun _ hx => hx.1)
    refine ⟨G, ⟨hG,fun i => ?_,fixed_bound hp hlim (hh.mono fun _ hx => hx.2.2)⟩,?_⟩
    · exact tendsto_nhds_unique (hlim i _ MeasurableSet.univ)
        (tendsto_const_nhds.congr' (hh.mono fun _ hx => (hx.2.1 i).symm))
    · suffices Tendsto id (U : Filter _) (𝓝 G) by simpa [Tendsto] using this
      rw [hem.isInducing.tendsto_nhds_iff,tendsto_pi_nhds]
      exact fun s => hlim s.1 _ s.2.property
  have hn : K.Nonempty := ⟨F,h.1.1,fun _ => rfl,le_rfl⟩
  let f (s : Test d) (X : ℕ → Measure (E d)) := (view X s).toReal
  have hf (X) (hx : X ∈ K) (s : Test d) : view X s ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ _) ((le_whole X s.1).trans hx.1 _)
  have ht (s) : ContinuousOn (f s) K := by
    intro X hx
    exact ((ENNReal.continuousAt_toReal (hf X hx s)).comp (f:=fun Y => view (d:=d) Y s)
      ((continuous_apply s).comp hem.continuous).continuousAt).continuousWithinAt
  have hs : ∀ X ∈ K, ∀ Y ∈ K, (∀ s, f s X = f s Y) → X = Y := by
    intro X hx Y hy he
    exact view_inj (funext fun s =>
      (ENNReal.toReal_eq_toReal_iff' (hf X hx s) (hf Y hy s)).mp (he s))
  obtain ⟨G,hG,he⟩ := extreme_exists hc hn f ht hs
  have hg : Allowed μ q R G := by
    refine ⟨hG.1,?_⟩
    unfold score
    simp_rw [hG.2.1]
    exact h.1.2
  refine ⟨G, ⟨hg,ne_top_of_le_ne_top h.2.1 hG.2.2, fun X w hx =>
    hG.2.2.trans (h.2.2 X w hx)⟩,?_⟩
  intro X Y hx hy hmx hmy hcx hcy hadd
  have hx' : X ∈ K := ⟨hx,fun i => (hmx i).trans (hG.2.1 i),hcx.trans hG.2.2⟩
  have hy' : Y ∈ K := ⟨hy,fun i => (hmy i).trans (hG.2.1 i),hcy.trans hG.2.2⟩
  refine he X hx' Y hy' fun s => ?_
  unfold f
  rw [← ENNReal.toReal_add (hf X hx' s) (hf Y hy' s),
    ← ENNReal.toReal_add (hf G hG s) (hf G hG s)]
  exact congrArg (fun W => (view W s).toReal) hadd
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain

/-- A nonzero finite atomless measure has distinct submeasures of equal mass.
Two disjoint positive open neighborhoods suffice after rescaling. -/
theorem twin {d : ℕ} {τ : Measure (E d)} [IsFiniteMeasure τ] [NoAtoms τ] (ht : τ ≠ 0) :
    ∃ ρ σ : Measure (E d), ρ ≤ τ ∧ σ ≤ τ ∧ ρ univ = σ univ ∧ ρ ≠ σ := by
  let bad := {x : E d | ∃ s ∈ 𝓝 x, τ s = 0}
  have hb : τ bad = 0 := by
    apply compl_mem_ae_iff.mp
    refine (HereditarilyLindelof_LindelofSets bad).compl_mem_sets_of_nhdsWithin ?_
    rintro x ⟨s, hs, hs0⟩
    exact ⟨s, nhdsWithin_le_nhds hs, compl_mem_ae_iff.mpr hs0⟩
  have hu : τ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp ht
  have hmany : badᶜ.Nontrivial := by
    by_contra h
    have hnull := measure_union_null hb ((Set.not_nontrivial_iff.mp h).measure_zero τ)
    rw [union_compl_self] at hnull
    exact hu hnull
  obtain ⟨x, hx, y, hy, hxy⟩ := hmany
  obtain ⟨s, t, hs, hyopen, hxs, hyt, hd⟩ := t2_separation hxy
  have hs0 : τ s ≠ 0 := fun h => hx ⟨s, hs.mem_nhds hxs, h⟩
  have ht0 : τ t ≠ 0 := fun h => hy ⟨t, hyopen.mem_nhds hyt, h⟩
  have down (a b : Set (E d)) : (τ a / τ univ) • τ.restrict b ≤ τ := by
    have hle : τ a / τ univ ≤ 1 := by
      rw [ENNReal.div_le_iff hu (measure_ne_top τ _), one_mul]
      exact measure_mono (subset_univ a)
    refine Measure.le_iff.mpr fun u hu₁ => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hu₁]
    exact (mul_le_of_le_one_left bot_le hle).trans (measure_mono inter_subset_left)
  refine ⟨_, _, down t s, down s t, ?_, ?_⟩
  · simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ← ENNReal.mul_div_right_comm]
    rw [mul_comm (τ t) (τ s)]
  · intro he
    have he' := congrArg (fun ν : Measure (E d) => ν s) he
    simp only [Measure.smul_apply, Measure.restrict_apply hs.measurableSet, inter_self,
      Set.disjoint_iff_inter_eq_empty.mp hd, measure_empty, smul_eq_mul, mul_zero] at he'
    exact (ENNReal.mul_pos (ENNReal.div_pos_iff.mpr ⟨ht0, measure_ne_top τ _⟩).ne' hs0).ne' he'

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain

variable {d : ℕ} {μ : Measure (E d)} {F A B : ℕ → Measure (E d)} {i j : ℕ}

private lemma sum_plus (A B : ℕ → Measure (E d)) :
    Measure.sum (A + B) = Measure.sum A + Measure.sum B :=
  (Measure.sum_add_sum A B).symm

private lemma sum_single (i : ℕ) (ρ : Measure (E d)) :
    Measure.sum (Pi.single i ρ : ℕ → Measure (E d)) = ρ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, tsum_eq_single i, Pi.single_eq_same]
  intro j hj
  rw [Pi.single_eq_of_ne hj]
  rfl

private lemma total_plus (p : ℝ) (A B : ℕ → Measure (E d)) (v : ℕ → E d) :
    total p (A + B) v = total p A v + total p B v := by
  simp only [total, Pi.add_apply, price_add, ENNReal.tsum_add]

/-- Two labels can each supply either member of a pair of common submeasures. -/
private lemma single_pair_le (hij : i ≠ j) {ρ σ : Measure (E d)}
    (hρ : ρ ≤ F i ⊓ F j) (hσ : σ ≤ F i ⊓ F j) :
    Pi.single i ρ + Pi.single j σ ≤ F := by
  intro k
  by_cases hi : k = i
  · subst k
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
    exact hρ.trans inf_le_left
  by_cases hj : k = j
  · subst k
    rw [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_same, zero_add]
    exact hσ.trans inf_le_right
  rw [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, add_zero]
  exact bot_le

private lemma opposite_pair [IsFiniteMeasure μ] [NoAtoms μ]
    (hf : Measure.sum F ≤ μ) (hij : i ≠ j) (hnd : ¬Disjoint (F i) (F j)) :
    ∃ A B : ℕ → Measure (E d), A ≤ F ∧ B ≤ F ∧ Measure.sum A = Measure.sum B ∧
      (∀ k, A k univ = B k univ) ∧ A ≠ B := by
  let τ := F i ⊓ F j
  have ht : τ ≠ 0 := fun h => hnd (disjoint_iff.mpr h)
  have hle : τ ≤ μ := inf_le_left.trans ((le_whole F i).trans hf)
  haveI : IsFiniteMeasure τ := isFiniteMeasure_of_le μ hle
  haveI : NoAtoms τ :=
    ⟨fun x => nonpos_iff_eq_zero.mp ((hle {x}).trans (measure_singleton x).le)⟩
  obtain ⟨ρ, σ, hρ, hσ, hmass, hne⟩ := twin ht
  refine ⟨_, _, single_pair_le hij hρ hσ, single_pair_le hij hσ hρ, ?_, ?_, ?_⟩
  · simp only [sum_plus, sum_single, add_comm]
  · intro k
    by_cases hi : k = i
    · subst k
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero, hmass]
    by_cases hj : k = j
    · subst k
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi, zero_add, hmass]
    simp only [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  · intro h
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at hi
    exact hne hi

private lemma replace_pair [IsFiniteMeasure μ] (hf : Measure.sum F ≤ μ)
    (hAF : A ≤ F) (hsum : Measure.sum A = Measure.sum B)
    (hmass : ∀ k, A k univ = B k univ) :
    F - A + A = F ∧ Measure.sum (F - A + B) ≤ μ ∧
    (∀ k, (F - A + B) k univ = F k univ) ∧ (F - A + B = F → A = B) := by
  have hc : F - A + A = F := by
    funext k
    haveI : IsFiniteMeasure (A k) := isFiniteMeasure_of_le μ
      ((hAF k).trans ((le_whole F k).trans hf))
    exact Measure.sub_add_cancel_of_le (hAF k)
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [sum_plus, ← hsum, ← sum_plus, hc]
    exact hf
  · intro k
    rw [Pi.add_apply, Measure.add_apply, ← hmass k, ← Measure.add_apply,
      ← Pi.add_apply, hc]
  · intro heq
    have hh : F + A = F + B := by
      calc
        F + A = F - A + B + A := congrArg (· + A) heq.symm
        _ = F - A + A + B := add_right_comm _ _ _
        _ = F + B := congrArg (· + B) hc
    funext k
    haveI : IsFiniteMeasure (F k) := isFiniteMeasure_of_le μ ((le_whole F k).trans hf)
    exact (Measure.add_right_inj (F k) _ _).mp (congrFun hh k)

/-- In an extreme minimum-cost allocation with frozen masses and centers,
every pair of distinct columns is mutually disjoint. -/
theorem purified {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ] [NoAtoms μ]
    {p q R : ℝ} {F : ℕ → Measure (E d)} {v : ℕ → E d}
    (h : Wins μ p q R F v)
    (he : ∀ X Y : ℕ → Measure (E d), Measure.sum X ≤ μ → Measure.sum Y ≤ μ →
      (∀ i, X i univ = F i univ) → (∀ i, Y i univ = F i univ) →
      total p X v ≤ total p F v → total p Y v ≤ total p F v → X + Y = F + F → X = F) :
    Pairwise (fun i j => Disjoint (F i) (F j)) := by
  intro i j hij
  by_contra hnd
  obtain ⟨A, B, hAF, hBF, hsum, hmass, hne⟩ := opposite_pair h.1.1 hij hnd
  obtain ⟨ha, hx, hxm, hxa⟩ := replace_pair h.1.1 hAF hsum hmass
  obtain ⟨hb, hy, hym, _⟩ := replace_pair h.1.1 hBF hsum.symm (fun k => (hmass k).symm)
  let X := F - A + B
  let Y := F - B + A
  have hxy : X + Y = F + F := by
    calc
      X + Y = (F - A + A) + (F - B + B) := by
        unfold X Y
        rw [add_add_add_comm, add_comm B A, add_add_add_comm]
      _ = F + F := by rw [ha, hb]
  have ht : total p X v + total p Y v = total p F v + total p F v := by
    rw [← total_plus, hxy, total_plus]
  have low (Z : ℕ → Measure (E d)) (hz : Measure.sum Z ≤ μ)
      (hm : ∀ k, Z k univ = F k univ) : total p F v ≤ total p Z v := by
    refine h.2.2 Z v ⟨hz, h.1.2.trans_eq ?_⟩
    exact tsum_congr fun k => congrArg (fun u : ℝ≥0∞ => u ^ q) (hm k).symm
  have ux : total p X v ≤ total p F v :=
    ENNReal.le_of_add_le_add_right h.2.1 ((add_le_add_left (low Y hy hym) _).trans_eq ht)
  have uy : total p Y v ≤ total p F v :=
    ENNReal.le_of_add_le_add_left h.2.1 ((add_le_add_right (low X hx hxm) _).trans_eq ht)
  exact hne (hxa (he X Y hx hy hxm hym ux uy hxy))

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable [IsProbabilityMeasure μ]

/-- The score of a true countable quantizer is well defined and gives
the budget after taking logarithms. -/
lemma rate_iff_score {T : E d → E d} (hT : Measurable T) (hc : (range T).Countable)
    (hq : 1 < q) : -log (∑' y, (μ.real {x | T x = y})^q)/(q-1) ≤ R ↔
      level q R ≤ ∑' y, (μ {x | T x = y})^q := by
  have hs := output_sum (μ:=μ) hT hc hq
  have he : ENNReal.ofReal (∑' y, (μ.real {x | T x = y})^q) =
      ∑' y, (μ {x | T x = y})^q := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.rpow_nonneg measureReal_nonneg _) hs.1]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (zero_lt_one.trans hq).le,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [← he,level, ENNReal.ofReal_le_ofReal_iff hs.2.le,
    ← Real.le_log_iff_exp_le hs.2,div_le_iff₀ (sub_pos.mpr hq),mul_comm R,neg_le]

omit [IsProbabilityMeasure μ] in
lemma total_eq_lintegral {T : E d → E d} (hfull : Measure.sum F = μ)
    (hT : ∀ i, ∀ᵐ x ∂F i, T x = v i) :
    total p F v = ∫⁻ x, ENNReal.ofReal (dist x (T x)^p) ∂μ := by
  rw [← hfull,lintegral_sum_measure,total]
  refine tsum_congr fun i => ?_
  apply lintegral_congr_ae
  filter_upwards [hT i] with x hx
  exact congrArg (fun y => ENNReal.ofReal (dist x y^p)) hx.symm

private lemma powers_le_merged {ι : Type*} (f : ι → ℝ≥0∞) (hq : 1 < q) :
    (∑' i, (f i)^q) ≤ (∑' i, f i)^q := by
  classical
  have aux (s : Finset ι) : (∑ i ∈ s, (f i)^q) ≤ (∑ i ∈ s, f i)^q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq.le)
  exact ENNReal.summable.tsum_le_of_sum_le fun s =>
    (aux s).trans (ENNReal.rpow_le_rpow
      (ENNReal.summable.sum_le_tsum s (fun _ _ => bot_le)) (zero_lt_one.trans hq).le)

omit [IsProbabilityMeasure μ] in
lemma score_le_merged {T : E d → E d} (hfull : Measure.sum F = μ)
    (hT : ∀ i, ∀ᵐ x ∂F i, T x = v i) (hq : 1 < q) :
    score q F ≤ ∑' y, (μ {x | T x = y})^q := by
  unfold score
  rw [← ENNReal.tsum_fiberwise _ v]
  refine ENNReal.tsum_le_tsum fun y => ?_
  apply (powers_le_merged (fun i : ↥(v ⁻¹' {y}) => F i.val univ) hq).trans
  refine ENNReal.rpow_le_rpow ?_ (zero_lt_one.trans hq).le
  rw [← hfull, Measure.sum_apply_of_countable]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p:=fun i => v i ∈ ({y} : Set (E d)))) (fun i => F i {x | T x = y}))
  refine ENNReal.tsum_le_tsum fun i => ?_
  apply measure_mono_ae
  filter_upwards [hT i.val] with x hx
  exact fun _ => hx.trans (show v i.val = y from i.property)

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable [IsProbabilityMeasure μ]

/-- Pairwise disjoint submeasures admit a simultaneous Borel index map. -/
lemma separate_plan (hs : Pairwise (fun i j => Disjoint (F i) (F j))) :
    ∃ g : E d → ℕ, Measurable g ∧ ∀ i, ∀ᵐ x ∂F i, g x = i := by
  classical
  let others (j : ℕ) := Measure.sum (fun i : {i : ℕ // i ≠ j} => F i.val)
  have hm (j : ℕ) : F j ⟂ₘ others j := by
    apply Measure.MutuallySingular.sum_right.mpr
    exact fun i => Measure.mutuallySingular_iff_disjoint.mpr (hs i.property.symm)
  let B (j : ℕ) : Set (E d) := (hm j).nullSetᶜ
  have hb (j : ℕ) : MeasurableSet (B j) := (hm j).measurableSet_nullSet.compl
  have hexact (i : ℕ) : ∀ᵐ x ∂F i, ∀ j, x ∈ B j ↔ j = i := by
    rw [ae_all_iff]
    intro j
    by_cases hij : j = i
    · subst j
      have ha : ∀ᵐ x ∂F i, x ∈ B i := by
        rw [ae_iff]
        simpa only [B,mem_compl_iff,not_not,setOf_mem_eq] using (hm i).measure_nullSet
      simpa using ha
    have ha : ∀ᵐ x ∂F i, x ∉ B j := by
      rw [ae_iff]
      simp only [not_not,setOf_mem_eq]
      have hz := (hm j).measure_compl_nullSet
      unfold others at hz
      rw [Measure.sum_apply_of_countable] at hz
      exact nonpos_iff_eq_zero.mp
        ((ENNReal.summable.le_tsum (⟨i,Ne.symm hij⟩ : {i : ℕ // i ≠ j})
          (fun _ _ => bot_le)).trans_eq hz)
    simpa only [iff_false_intro hij,iff_false] using ha
  let U := ⋃ j, B j
  have hu : MeasurableSet U := MeasurableSet.iUnion hb
  let P (x : E d) (i : ℕ) := x ∈ B i ∨ x ∉ U
  have ht (x : E d) : ∃ i, P x i := by
    by_cases h : x ∈ U
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    exact ⟨0,Or.inr h⟩
  refine ⟨fun x => Nat.find (ht x),measurable_find ht (fun i => (hb i).union hu.compl),?_⟩
  intro i
  filter_upwards [hexact i] with x hx
  have hu' : x ∈ U := mem_iUnion.mpr ⟨i,(hx i).mpr rfl⟩
  exact (hx _).mp ((Nat.find_spec (ht x)).resolve_right (not_not.mpr hu'))

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}
variable [IsProbabilityMeasure μ]

/-- Enumerate the actual output points injectively. Unused slots have zero measure. -/
theorem to_plan_full (hp : 0 < p) (hq : 1 < q) {T : E d → E d}
    (hT : Measurable T) (hc : (range T).Countable)
    (hi : Integrable (fun x => dist x (T x)^p) μ)
    (hpay : -log (∑' y, (μ.real {x | T x = y})^q)/(q-1) ≤ R) :
    ∃ F v, Allowed μ q R F ∧ total p F v = ENNReal.ofReal (∫ x, dist x (T x)^p ∂μ) ∧
      Measure.sum F = μ ∧ ∀ i, ∀ᵐ x ∂F i, T x = v i := by
  classical
  letI := hc.to_subtype
  letI : Nonempty (range T) := ⟨⟨T 0,mem_range_self _⟩⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (range T)
  let f (x : E d) : range T := ⟨T x,mem_range_self _⟩
  let g (x : E d) := e (f x)
  let w (i : ℕ) := (Function.invFun e i).val
  have hg : Measurable g := (measurable_of_countable e).comp hT.subtype_mk
  let A (i : ℕ) := {x | g x = i}
  let H (i : ℕ) := μ.restrict (A i)
  have ha (i : ℕ) : MeasurableSet (A i) := hg (measurableSet_singleton i)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij ((show g x = i from hx).symm.trans hy)
  have hfull : Measure.sum H = μ := by
    unfold H
    rw [← Measure.restrict_iUnion hd ha,show (⋃ i, A i) = univ from
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨g x,rfl⟩,Measure.restrict_univ]
  have hw (i : ℕ) : ∀ᵐ x ∂H i, T x = w i := by
    filter_upwards [ae_restrict_mem (μ:=μ) (ha i)] with x hx
    change e (f x) = i at hx
    rw [← hx]
    exact (congrArg Subtype.val (Function.leftInverse_invFun he (f x))).symm
  refine ⟨H,w,⟨hfull.le,?_⟩,?_,hfull,hw⟩
  · have hs := (rate_iff_score (μ:=μ) hT hc hq).mp hpay
    have hsupport : Function.support (fun y => (μ {x | T x = y})^q) ⊆ range T := by
      intro y h
      by_contra hy
      have he' : {x | T x = y} = ∅ := eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx⟩
      apply h
      change (μ {x | T x = y})^q = 0
      rw [he',measure_empty,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hq)]
    rw [← tsum_subtype_eq_of_support_subset hsupport] at hs
    apply hs.trans
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective he (fun i => (H i univ)^q))
    apply le_of_eq
    refine tsum_congr fun y => ?_
    have he' : {x | T x = y.val} = A (e y) := by
      ext x
      change T x = y.val ↔ e (f x) = e y
      exact ⟨fun hx => congrArg e (Subtype.ext hx), fun hx => congrArg Subtype.val (he hx)⟩
    unfold H
    rw [he',Measure.restrict_apply_univ]
  rw [total_eq_lintegral hfull hw,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (Real.zero_rpow hp.ne').symm.le.trans
      (Real.rpow_le_rpow le_rfl dist_nonneg hp.le))]

theorem to_plan_map (hp : 0 < p) (hq : 1 < q) {T : E d → E d}
    (hT : Measurable T) (hc : (range T).Countable)
    (hi : Integrable (fun x => dist x (T x)^p) μ)
    (hpay : -log (∑' y, (μ.real {x | T x = y})^q)/(q-1) ≤ R) :
    ∃ F v, Allowed μ q R F ∧ total p F v = ENNReal.ofReal (∫ x, dist x (T x)^p ∂μ) ∧
      ∀ i, ∀ᵐ x ∂F i, T x = v i := by
  obtain ⟨F,v,hf,he,_,hw⟩ := to_plan_full hp hq hT hc hi hpay
  exact ⟨F,v,hf,he,hw⟩

theorem to_plan (hp : 0 < p) (hq : 1 < q) {z : ℝ} (hz : z ∈ costs μ p q R) :
    ∃ F v, Allowed μ q R F ∧ total p F v = ENNReal.ofReal z := by
  obtain ⟨T,hT,hc,hi,hpay,rfl⟩ := hz
  obtain ⟨G,w,hg,he,_⟩ := to_plan_map hp hq hT hc hi hpay
  exact ⟨G,w,hg,he⟩

/-- Convert mutually singular component measures to a deterministic map and
charge actual output masses after merging coincident reconstruction points. -/
theorem from_plan (hp : 0 < p) (hq : 1 < q) (h : Wins μ p q R F v)
    (hfull : Measure.sum F = μ) (hs : Pairwise (fun i j => Disjoint (F i) (F j))) :
    (total p F v).toReal ∈ costs μ p q R := by
  obtain ⟨g,hg,hg'⟩ := separate_plan hs
  let T (x : E d) := v (g x)
  have hT : Measurable T := (measurable_of_countable v).comp hg
  have hc : (range T).Countable := (countable_range v).mono
    (by rintro _ ⟨x,rfl⟩; exact ⟨g x,rfl⟩)
  have hw (i : ℕ) : ∀ᵐ x ∂F i, T x = v i := by
    filter_upwards [hg' i] with x hx
    exact congrArg v hx
  have he := total_eq_lintegral (p:=p) hfull hw
  have hn (x : E d) : 0 ≤ dist x (T x)^p :=
    (Real.zero_rpow hp.ne').symm.le.trans (Real.rpow_le_rpow le_rfl dist_nonneg hp.le)
  have hi : Integrable (fun x => dist x (T x)^p) μ := by
    refine ⟨((measurable_id.dist hT).pow_const p).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact he ▸ lt_top_iff_ne_top.mpr h.2.1
  refine ⟨T,hT,hc,hi,(rate_iff_score hT hc hq).mpr
    (h.1.2.trans (score_le_merged hfull hw hq)),?_⟩
  rw [he,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hi.aestronglyMeasurable]
end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}


/-- A candidate new column from the unused part of a countable allocation. -/
def CheapColumn (ν : Measure (E d)) (p q c : ℝ) : Prop :=
  ∃ (w : E d) (ρ : Measure (E d)), ρ ≤ ν ∧ 0 < (ρ univ).toReal ∧ (ρ univ).toReal < 1 ∧
      price p w ρ < ENNReal.ofReal (c * (ρ univ).toReal ^q)

lemma column_of_ball [IsFiniteMeasure ν] (hν : ν univ < 1)
    (hp : 0 < p) {c : ℝ} (hc : 0 < c) (w : E d) {t : ℝ} (ht : 0 ≤ t)
    (hz : 0 < ν.real (Metric.closedBall w t))
    (hg : ν.real (Metric.closedBall w t) * t^p < c * ν.real (Metric.closedBall w t) ^q) :
    CheapColumn ν p q c := by
  let B := Metric.closedBall w t
  let z := ν.real B
  have hz1 : z < 1 := by
    have hlt' := (measure_mono (subset_univ B)).trans_lt hν
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top ν B) ENNReal.one_ne_top).mpr hlt'
  have hprice : price p w (ν.restrict B) ≤ ENNReal.ofReal (z * t^p) := by
    rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg ht p),
      show ENNReal.ofReal z = ν B from ENNReal.ofReal_toReal (measure_ne_top ν B),
      ← Measure.restrict_apply_univ, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_closedBall)] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg (Metric.mem_closedBall.mp hx) hp.le)
  refine ⟨w,ν.restrict B,Measure.restrict_le_self,?_⟩
  rw [Measure.restrict_apply_univ]
  refine ⟨hz,hz1,hprice.trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (Real.rpow_pos_of_pos hz q))).mpr hg

/-- A positive residual has a ball with cost smaller than any prescribed
positive multiple of the q-power of its mass. No density of the source is needed. -/
lemma residual_ball [IsFiniteMeasure ν] (hne : ν ≠ 0) (hν : ν univ < 1)
    (hd : 1 ≤ d) (hp : 0 < p) (hq : 1 < q) (hlo : q < 1+p/d) {c : ℝ} (hc : 0 < c) :
    ∃ (w : E d) (ρ : Measure (E d)), ρ ≤ ν ∧ 0 < (ρ univ).toReal ∧ (ρ univ).toReal < 1 ∧
      price p w ρ < ENNReal.ofReal (c * (ρ univ).toReal ^q) := by
  have h0 : ν univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hne
  have hfin : ν univ ≠ ⊤ := measure_ne_top _ _
  let ξ := (ν univ)⁻¹ • ν
  haveI : IsProbabilityMeasure ξ :=
    ⟨by rw [show ξ = _ from rfl,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 hfin]⟩
  obtain ⟨w,L,hL,hb⟩ := (local_lower (μ:=ξ)).exists
  have hx (A : Set (E d)) : (ν univ).toReal * ξ.real A = ν.real A := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    unfold ξ
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h0 hfin,one_mul]
  have hpos := mul_pos (ENNReal.toReal_pos h0 hfin) hL
  have hsmall := gain_small hd hq hlo hpos hc
  obtain ⟨t,ht,hL',hg⟩ := (Eventually.exists ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t
    from self_mem_nhdsWithin).and (hb.and hsmall)))
  let B := Metric.closedBall w t
  let z := ν.real B
  have hl : (ν univ).toReal * L * t^d ≤ z := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hL' ENNReal.toReal_nonneg).trans_eq (hx B)
  have hz := (mul_pos hpos (pow_pos ht d)).trans_le hl
  exact column_of_ball hν hp hc w ht.le hz (hg z hl)

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}

private lemma free_column [NoAtoms μ] (hν : ν ≤ μ) (w : E d)
    (hcost : price p w ν = 0) : ν univ = 0 := by
  have ha := (lintegral_eq_zero_iff (show Measurable
    (fun x : E d => ENNReal.ofReal (dist x w ^ p)) by fun_prop)).mp hcost
  have hb : ∀ᵐ x ∂ν, x ≠ w := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp ((hν {w}).trans (measure_singleton w).le)
  have he : (univ : Set (E d)) =ᵐ[ν] (∅ : Set (E d)) := by
    filter_upwards [ha,hb] with x hx hne
    exact False.elim ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (dist_pos.mpr hne) p)).ne' hx)
  rw [measure_congr he,measure_empty]

lemma paid [NoAtoms μ] (hq : 1 < q) (h : Allowed μ q R F) (v : ℕ → E d) :
    0 < total p F v := by
  have hpos : 0 < score q F := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le h.2
  by_contra! htot
  apply hpos.ne'
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  have hh := nonpos_iff_eq_zero.mp ((price_le p F v i).trans htot)
  rw [free_column ((le_whole F i).trans h.1) (v i) hh,
    ENNReal.zero_rpow_of_pos (zero_lt_one.trans hq)]

private lemma score_le [IsProbabilityMeasure μ] (hq : 1 < q) (h : Allowed μ q R F) :
    score q F ≤ Measure.sum F univ := by
  rw [Measure.sum_apply _ MeasurableSet.univ,score]
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.rpow_le_self_of_le_one _ hq.le
  exact (show F i univ ≤ μ univ from (le_whole F i).trans h.1 univ).trans_eq measure_univ

/-- Scale all old columns by a common factor to buy the new column. -/
private lemma purchase {D S Z P : ℝ≥0∞} (hD : D ≠ ⊤) (hS : S ≤ 1)
    (hz : 0 < Z.toReal) (hz1 : Z.toReal < 1) (hq : 1 < q)
    (hp : P < ENNReal.ofReal (D.toReal / q * Z.toReal ^ q)) :
    ∃ α : ℝ≥0∞, α ≤ 1 ∧ S ≤ Z^q + α^q*S ∧ P + α*D < D := by
  let z := Z.toReal
  let a := 1 - z^q/q
  have hq0 := zero_lt_one.trans hq
  obtain ⟨hzq,hzq',hpow⟩ := small_pay le_rfl hz hz1 hq
  have ha : 0 ≤ a := sub_nonneg.mpr (hzq'.trans hz1.le)
  have ha' : a ≤ 1 := sub_le_self _ hzq.le
  have hzf : Z ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hz
    exact lt_irrefl _ hz
  rw [Real.one_rpow] at hpow
  change 1 ≤ a^q + z^q at hpow
  have hpay := ENNReal.ofReal_le_ofReal hpow
  rw [ENNReal.ofReal_one, ENNReal.ofReal_add (Real.rpow_nonneg ha _) (Real.rpow_nonneg hz.le _),
    ← ENNReal.ofReal_rpow_of_nonneg ha hq0.le, ← ENNReal.ofReal_rpow_of_nonneg hz.le hq0.le,
    ENNReal.ofReal_toReal hzf, add_comm] at hpay
  refine ⟨ENNReal.ofReal a, ENNReal.ofReal_le_one.mpr ha', ?_, ?_⟩
  · calc
      S = 1*S := (one_mul S).symm
      _ ≤ (Z^q + ENNReal.ofReal a ^q)*S := by gcongr
      _ ≤ _ := by rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right bot_le hS) _
  · have he : D.toReal / q * z^q + a*D.toReal = D.toReal := by unfold a; ring
    have he' := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg ha ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hD] at he'
    exact (ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hp).trans_eq he'

private lemma improve {α : ℝ≥0∞} (hq : 1 < q) (h : Wins μ p q R F v)
    (w : E d) (hν : ν + Measure.sum F ≤ μ) (hα : α ≤ 1)
    (hs : score q F ≤ (ν univ)^q + α^q*score q F)
    (hc : price p w ν + α*total p F v < total p F v) : False := by
  let G : ℕ → Measure (E d) := fun n => Nat.casesOn n ν (fun i => α • F i)
  let u : ℕ → E d := fun n => Nat.casesOn n w v
  have hG0 : G 0 = ν := rfl
  have hGs (i : ℕ) : G (i+1) = α • F i := rfl
  have hu0 : u 0 = w := rfl
  have hus (i : ℕ) : u (i+1) = v i := rfl
  have ha : Allowed μ q R G := by
    constructor
    · refine le_trans (b := ν + Measure.sum F) (Measure.le_iff.mpr ?_) hν
      intro S hS
      rw [Measure.sum_apply _ hS,tsum_eq_zero_add' ENNReal.summable,hG0]
      simp_rw [hGs,Measure.smul_apply,smul_eq_mul]
      rw [ENNReal.tsum_mul_left,← Measure.sum_apply F hS,Measure.add_apply]
      exact add_le_add_left (mul_le_of_le_one_left bot_le hα) _
    · refine (h.1.2.trans hs).trans_eq ?_
      symm
      rw [score,tsum_eq_zero_add' ENNReal.summable,hG0]
      simp_rw [hGs,Measure.smul_apply,smul_eq_mul,ENNReal.mul_rpow_of_nonneg _ _
        (zero_lt_one.trans hq).le]
      rw [ENNReal.tsum_mul_left]
      rfl
  have he : total p G u = price p w ν + α * total p F v := by
    rw [total,tsum_eq_zero_add' ENNReal.summable,hG0,hu0]
    simp_rw [hGs,hus,price_scale]
    rw [ENNReal.tsum_mul_left]
    rfl
  exact hc.not_ge ((h.2.2 G u ha).trans_eq he)



lemma residual_small [IsProbabilityMeasure μ]
    (hq : 1 < q) (h : Allowed μ q R F) : (μ - Measure.sum F) univ < 1 := by
  haveI : IsFiniteMeasure (Measure.sum F) := isFiniteMeasure_of_le μ h.1
  let ξ := μ - Measure.sum F
  haveI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ Measure.sub_le
  have hξ : ξ + Measure.sum F = μ := Measure.sub_add_cancel_of_le h.1
  have hpos : 0 < score q F := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le h.2
  have hh := ENNReal.lt_add_right (measure_ne_top ξ univ) (hpos.trans_le (score_le hq h)).ne'
  rwa [← Measure.add_apply,hξ,show μ univ = 1 from measure_univ] at hh

lemma no_cheap_column [IsProbabilityMeasure μ] (hq : 1 < q) (h : Wins μ p q R F v) :
    ¬ CheapColumn (μ - Measure.sum F) p q ((total p F v).toReal / q) := by
  haveI : IsFiniteMeasure (Measure.sum F) := isFiniteMeasure_of_le μ h.1.1
  have hξ : (μ - Measure.sum F) + Measure.sum F = μ := Measure.sub_add_cancel_of_le h.1.1
  rintro ⟨w,ρ,hρ,hz,hz1,hprice⟩
  have hS1 : score q F ≤ 1 := (score_le hq h.1).trans ((h.1.1 univ).trans_eq measure_univ)
  obtain ⟨α,hα,hs,hd'⟩ := purchase h.2.1 hS1 hz hz1 hq hprice
  exact improve hq h w ((add_le_add_right hρ _).trans_eq hξ) hα hs hd'

/-- Abstract no-residual criterion. -/
theorem full_sum_of_cheap_column [IsProbabilityMeasure μ] [NoAtoms μ]
    (hq : 1 < q) (h : Wins μ p q R F v)
    (hb : ∀ ν : Measure (E d), ∀ [IsFiniteMeasure ν], ν ≤ μ → ν ≠ 0 → ν univ < 1 →
      ∀ c : ℝ, 0 < c → CheapColumn ν p q c) : Measure.sum F = μ := by
  haveI : IsFiniteMeasure (Measure.sum F) := isFiniteMeasure_of_le μ h.1.1
  let ξ := μ - Measure.sum F
  haveI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ Measure.sub_le
  have hξ : ξ + Measure.sum F = μ := Measure.sub_add_cancel_of_le h.1.1
  by_contra hne
  have hres : ξ ≠ 0 := by
    intro hz
    rw [hz,zero_add] at hξ
    exact hne hξ
  have hc := div_pos (ENNReal.toReal_pos (paid (p:=p) hq h.1 v).ne' h.2.1)
    (zero_lt_one.trans hq)
  exact no_cheap_column hq h (hb ξ Measure.sub_le hres (residual_small hq h.1) _ hc)

/-- A finite-cost winning allocation below critical order uses the entire source.
Neither a density nor a moment assumption is required. -/
theorem full_sum [IsProbabilityMeasure μ] [NoAtoms μ]
    (hd : 1 ≤ d) (hp : 0 < p) (hq : 1 < q) (hlo : q < 1+p/d)
    (h : Wins μ p q R F v) : Measure.sum F = μ := by
  apply full_sum_of_cheap_column hq h
  intro ν _ _ hne hν c hc
  exact residual_ball hne hν hd hp hq hlo hc

end Attain
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain
variable {d : ℕ} {p q R : ℝ} {μ ν : Measure (E d)} {F : ℕ → Measure (E d)} {v : ℕ → E d}

variable [IsProbabilityMeasure μ] [NoAtoms μ]

theorem deterministic (hp : 0 < p) (hq : 1 < q) (hR : 0 < R)
    (hall : ∀ F v, Wins μ p q R F v → Measure.sum F = μ) :
    ∃ F v, Wins μ p q R F v ∧ (total p F v).toReal ∈ costs μ p q R := by
  obtain ⟨_,v,h⟩ := relaxed (μ:=μ) hp hq hR
  obtain ⟨G,hg,he⟩ := extreme_plan hp h
  exact ⟨G,v,hg,from_plan hp hq hg (hall _ _ hg) (purified hg he)⟩

omit [NoAtoms μ] in
theorem wins_le (hp : 0 < p) (hq : 1 < q) (h : Wins μ p q R F v) {z : ℝ}
    (hz : z ∈ costs μ p q R) : (total p F v).toReal ≤ z := by
  have hn : 0 ≤ z := by
    obtain ⟨_,_,_,_,_,rfl⟩ := hz
    exact integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _
  obtain ⟨G,w,hg,hw⟩ := to_plan hp hq hz
  exact (ENNReal.toReal_le_of_le_ofReal hn (by rw [← hw]; exact h.2.2 G w hg))

theorem minimum_of_full (hp : 0 < p) (hq : 1 < q) (hR : 0 < R)
    (hall : ∀ F v, Wins μ p q R F v → Measure.sum F = μ) :
    IsLeast (costs μ p q R) (sInf (costs μ p q R)) := by
  obtain ⟨F,v,h,hc⟩ := deterministic hp hq hR hall
  have hl : IsLeast (costs μ p q R) (total p F v).toReal :=
    ⟨hc,fun _ hz => wins_le hp hq h hz⟩
  rw [hl.csInf_eq]
  exact hl

theorem minimum (hd : 1 ≤ d) (hp : 0 < p) (hq : 1 < q) (hR : 0 < R) (hlo : q < 1+p/d) :
    IsLeast (costs μ p q R) (sInf (costs μ p q R)) :=
  minimum_of_full hp hq hR fun _ _ h => full_sum hd hp hq hlo h
end Attain
end
end
