import Minimum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

section
open MeasureTheory Real Set
open scoped Topology
noncomputable section
open Solid
open Flat
namespace Quant
def rad (k m : ℕ) (t : ℝ) : ℝ := (t/((m:ℝ)*vol k 1))^(1/(k:ℝ))
lemma rad_pos {k m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < rad k m t := by
  have := unit_pos k
  unfold rad
  positivity

lemma rad_vol {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (m:ℝ)*vol k (rad k m t) = t := by
  have hu := unit_pos k
  have hk' : 0 < (k:ℝ) := by positivity
  rw [vol_scale _ (rad_pos hm ht),rad,← Real.rpow_mul_natCast (by positivity),
    one_div,inv_mul_cancel₀ hk'.ne',Real.rpow_one]
  field_simp

end Quant
open Quant
namespace Budget
variable {k m : ℕ} {u : ℝ}
lemma vol_prod_eq (F : Fin m → ℝ → ℝ) :
    (∫ x : E m, ∏ i, F i (x i)) = ∏ i, ∫ x, F i x := by
  have hh : MeasurableEmbedding (WithLp.ofLp : E m → Fin m → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph.measurableEmbedding
  refine ((PiLp.volume_preserving_ofLp (Fin m)).integral_comp hh
    (fun x : Fin m → ℝ => ∏ i, F i (x i))).trans ?_
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod F

end Budget
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

def dens (h : E d → ℝ) : Measure (E d) := volume.withDensity (fun x => ENNReal.ofReal (h x))

def Layers (f g : E d → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ b : ℝ, 0 ≤ b ∧
    volume {x | s < f x} = volume (Metric.ball (0 : E d) b) ∧
    {x | s < g x} =ᵐ[volume] Metric.ball (0 : E d) b

def bump (p c : ℝ) (v x : E d) : ℝ := max (c-dist x v ^ p) 0

def mass (q R : ℝ) := exp (-((q-1)/q*R))

def moment (ν : Measure (E d)) (p r : ℝ) := ∫ x in Metric.closedBall 0 r, dist x 0 ^ p ∂ν

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

def reward (p c : ℝ) (g : E d → E d) (s : Finset (E d)) (w : E d → ℝ) (x : E d) :=
  ∑ i ∈ s, {y | g y = i}.indicator (bump p (c*w i) i) x

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p c : ℝ}

/-- A truncated power potential is integrable on the full ambient space. -/
theorem bump_int (hp : 0 < p) (c : ℝ) (v : E d) : Integrable (bump p c v) := by
  have h : Continuous (bump p c v) := by
    unfold bump
    fun_prop (disch := positivity)
  apply h.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall v ((max c 0)^p⁻¹)) ?_
  intro x hx
  rw [Metric.mem_closedBall,not_le] at hx
  have hu := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right c 0) _) hx.le hp.le
  rw [Real.rpow_inv_rpow (le_max_right c 0) hp.ne'] at hu
  exact max_eq_right (sub_nonpos.mpr ((le_max_left _ _).trans hu))

/-- The integral scales by weight times the Jacobian of the radial dilation.
The formula includes the degenerate case of a zero weight. -/
theorem bump_scale (hd : 1 ≤ d) (hp : 0 < p) (_hc : 0 ≤ c) {w : ℝ}
    (hw : 0 ≤ w) (v : E d) :
    (∫ x, bump p (c*w) v x) =
      w^(1+(d:ℝ)/p) * ∫ x, bump p c (0:E d) x := by
  rcases hw.eq_or_lt with h|hw
  · subst w
    have he : bump p (c*0) v = fun _ => 0 := by
      ext x
      rw [bump,mul_zero,zero_sub]
      exact max_eq_right (neg_nonpos.mpr (rpow_nonneg dist_nonneg _))
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    rw [he,integral_zero,zero_rpow (show 1+(d:ℝ)/p ≠ 0 by positivity),zero_mul]
  let t := w^p⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hw _
  have htp : t^p = w := Real.rpow_inv_rpow hw.le hp.ne'
  have hid (x : E d) :
      bump p (c*w) v (x+v) = w * bump p c (0:E d) (t⁻¹ • x) := by
    rw [bump,bump,dist_comm (x+v) v,dist_add_self_right,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow ht.le,htp,mul_max_of_nonneg _ _ hw.le,mul_zero,mul_sub,
      ← mul_assoc w,mul_inv_cancel₀ hw.ne',one_mul,mul_comm w c]
  rw [← integral_add_right_eq_self (μ:=volume) (bump p (c*w) v) v]
  simp_rw [hid]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le,
    finrank_euclideanSpace_fin,smul_eq_mul,Real.rpow_add hw,Real.rpow_one]
  have hpow : t ^ d = w ^ ((d:ℝ)/p) := by
    rw [div_eq_mul_inv,mul_comm (d:ℝ),Real.rpow_mul_natCast hw.le]
  rw [hpow,mul_assoc]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

variable {g : E d → E d} {s : Finset (E d)} {w : E d → ℝ}

lemma bump_pospart (p c : ℝ) (v x : E d) : 0 ≤ bump p c v x := le_max_right _ _

lemma bump_borel (_hp : 0 < p) (c : ℝ) (v : E d) : Measurable (bump p c v) := by
  unfold bump
  fun_prop

lemma rw_borel (hp : 0 < p) (hg : Measurable g) (c : ℝ) (s : Finset (E d))
    (w : E d → ℝ) : Measurable (reward p c g s w) :=
  Finset.measurable_sum _ fun _ _ => (bump_borel hp _ _).indicator
    (measurableSet_eq_fun hg measurable_const)

lemma rw_volume (hp : 0 < p) (hg : Measurable g) (c : ℝ) (s : Finset (E d))
    (w : E d → ℝ) : Integrable (reward p c g s w) :=
  integrable_finset_sum _ fun _ _ => (bump_int hp _ _).indicator
    (measurableSet_eq_fun hg measurable_const)

lemma rw_nn (g : E d → E d) (p c : ℝ) (s : Finset (E d))
    (w : E d → ℝ) (x : E d) : 0 ≤ reward p c g s w x := by
  apply Finset.sum_nonneg
  intro i _
  rw [Set.indicator]
  split
  · exact bump_pospart _ _ _ _
  exact le_rfl


lemma reward_bound (g : E d → E d) (p c : ℝ) (ht : 0 ≤ t)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (x : E d) :
    reward p c g s w x ≤ t + ∑ i ∈ s, bump p ((c-t)*w i) i x := by
  classical
  have hn (i : E d) (_hi : i ∈ s) := bump_pospart p ((c-t)*w i) i x
  unfold reward
  by_cases h : g x ∈ s
  · rw [Finset.sum_eq_single_of_mem (g x) h]
    · rw [indicator_of_mem (show x ∈ {y | g y = g x} from rfl)]
      refine le_trans ?_ (add_le_add_left (Finset.single_le_sum hn h) t)
      rw [bump,bump]
      refine max_le ?_ (add_nonneg ht (le_max_right _ _))
      linarith only [mul_le_of_le_one_right ht (hw _ h).2,
        le_max_left ((c-t)*w (g x)-dist x (g x)^p) (0:ℝ)]
    intro i _ hi
    exact indicator_of_notMem (show x ∉ {y | g y = i} from Ne.symm hi) _
  rw [Finset.sum_eq_zero]
  · exact add_nonneg ht (Finset.sum_nonneg hn)
  intro i hi
  exact indicator_of_notMem (show x ∉ {y | g y = i} from fun he => h (he.symm ▸ hi)) _

lemma weight_integral (hd : 1 ≤ d) (hp : 0 < p) (hc : 0 ≤ c)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hn : (∑ i ∈ s, (w i)^(1+(d:ℝ)/p)) ≤ 1) :
    (∫ x, ∑ i ∈ s, bump p (c*w i) i x) ≤ ∫ x, bump p c (0 : E d) x := by
  rw [integral_finset_sum _ (fun _ _ => bump_int hp _ _)]
  have h := mul_le_of_le_one_left (integral_nonneg (μ:=volume) (bump_pospart p c (0:E d))) hn
  rw [Finset.sum_mul] at h
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i hi =>
    bump_scale hd hp hc (hw i hi).1 i)) h

lemma reward_set (hd : 1 ≤ d) (hp : 0 < p) (hg : Measurable g)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hn : (∑ i ∈ s, (w i)^(1+(d:ℝ)/p)) ≤ 1)
    (ht : 0 ≤ t) (hc : t ≤ c) (S : Set (E d)) (hS : MeasurableSet S) (hV : volume S ≠ ⊤) :
    (∫ x in S, reward p c g s w x) ≤ volume.real S * t + ∫ x, bump p (c-t) (0:E d) x := by
  have hi : Integrable (fun x => ∑ i ∈ s, bump p ((c-t)*w i) i x) :=
    integrable_finset_sum _ (fun _ _ => bump_int hp _ _)
  have hj : IntegrableOn (fun _ => t) S := integrableOn_const hV
  have h := setIntegral_mono_on (rw_volume hp hg c s w).integrableOn
    (hj.add hi.integrableOn) hS (fun x _ => reward_bound g p c ht hw x)
  simp only [Pi.add_apply] at h
  rw [integral_add hj hi.integrableOn,setIntegral_const,smul_eq_mul] at h
  have hnn : 0 ≤ᵐ[volume] fun x => ∑ i ∈ s, bump p ((c-t)*w i) i x :=
    ae_of_all _ fun _ => Finset.sum_nonneg (fun _ _ => bump_pospart _ _ _ _)
  exact h.trans (add_le_add_left ((setIntegral_le_integral hi hnn).trans
    (weight_integral hd hp (sub_nonneg.mpr hc) hw hn)) _)

lemma tight (hd : ℕ) (hp : 0 < p) (_hc : 0 ≤ c) {b : ℝ} (hb : 0 ≤ b) :
    let B := Metric.ball (0 : E hd) b
    let u := max (c-b^p) 0
    volume.real B * u + (∫ x, bump p (c-u) (0 : E hd) x) =
      ∫ x in B, bump p c (0 : E hd) x := by
  intro B u
  have hz : ∀ x ∉ B, bump p (c-u) (0:E hd) x = 0 := by
    intro x hx
    have h : b ≤ dist x 0 := le_of_not_gt hx
    apply max_eq_right
    have h' : c - b^p ≤ u := le_max_left _ _
    linarith only [h',Real.rpow_le_rpow hb h hp.le]
  have he : EqOn (fun x => u + bump p (c-u) (0:E hd) x) (bump p c 0) B := by
    intro x hx
    have h := Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.mp hx).le hp.le
    change u + max (c-u-dist x 0 ^ p) 0 = max (c-dist x 0 ^ p) 0
    rcases le_total c (b^p) with he|he
    · rw [show u = 0 from max_eq_right (sub_nonpos.mpr he),zero_add,sub_zero]
    rw [show u = c-b^p from max_eq_left (sub_nonneg.mpr he),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  have hi : IntegrableOn (fun _ => u) B := integrableOn_const measure_ball_lt_top.ne
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_congr_fun measurableSet_ball he,integral_add hi (bump_int hp _ _).integrableOn,
    setIntegral_const,smul_eq_mul]

/-- For all equal volumes, a single centered cap dominates the sum of
the assigned caps if the dual mass constraint holds. -/
theorem compare_set (hd : 1 ≤ d) (hp : 0 < p) (hg : Measurable g)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hn : (∑ i ∈ s, (w i)^(1+(d:ℝ)/p)) ≤ 1)
    (hc : 0 ≤ c) (S : Set (E d)) (b : ℝ) (hS : MeasurableSet S) (hb : 0 ≤ b)
    (hV : volume S = volume (Metric.ball (0:E d) b)) :
    (∫ x in S, reward p c g s w x) ≤ ∫ x in Metric.ball (0:E d) b, bump p c (0:E d) x := by
  have hu : max (c-b^p) 0 ≤ c := max_le (sub_le_self _ (rpow_nonneg hb _)) hc
  have h := reward_set hd hp hg hw hn (le_max_right _ _) hu S hS (by rw [hV]; exact measure_ball_lt_top.ne)
  rw [measureReal_def,hV] at h
  exact h.trans_eq (tight d hp hc hb)

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ}

/-- Exchange density and payoff before applying layer cake. This identity uses
nonnegative integrals and hence needs no prior integrability of the slices. -/
lemma layer_swap {f F : E d → ℝ} (hf : Measurable f) (hF : Measurable F)
    (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂dens f) =
    ∫⁻ s in Ioi (0 : ℝ), dens F {x | s < f x} := by
  rw [← lintegral_eq_lintegral_meas_lt (dens F)
    (show 0 ≤ᵐ[dens F] f from ae_of_all _ hf0) hf.aemeasurable]
  unfold dens
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hF.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hF.ennreal_ofReal hf.ennreal_ofReal,
    mul_comm]

/-- Comparison on every pair of ordinary sets of the same volume, the second
a centered ball, transfers to a weighted comparison when the densities have
the corresponding matching superlevels. -/
theorem transfer {f g F G : E d → ℝ} [IsProbabilityMeasure (dens f)]
    [IsProbabilityMeasure (dens g)] (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hl : Layers f g)
    (hF : Measurable F) (hG : Measurable G) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hi : Integrable F (dens f)) (hj : Integrable G (dens g))
    (h : ∀ (S : Set (E d)) (b : ℝ), MeasurableSet S → 0 ≤ b →
      volume S = volume (Metric.ball (0 : E d) b) →
      (∫ x in S, F x) ≤ ∫ x in Metric.ball (0 : E d) b, G x)
    (hFi : Integrable F) (hGi : Integrable G) :
    (∫ x, F x ∂dens f) ≤ ∫ x, G x ∂dens g := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hG0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hF0),
    ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hG0),
    layer_swap hf hF hf0,layer_swap hg hG hg0]
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  obtain ⟨b,hb,hv,he⟩ := hl s hs
  have hS : MeasurableSet {x | s < f x} := measurableSet_lt measurable_const hf
  have hT : MeasurableSet {x | s < g x} := measurableSet_lt measurable_const hg
  unfold dens
  rw [withDensity_apply _ hS,withDensity_apply _ hT,
    ← ofReal_integral_eq_lintegral_ofReal hFi.integrableOn (ae_of_all _ hF0),
    ← ofReal_integral_eq_lintegral_ofReal hGi.integrableOn (ae_of_all _ hG0),
    setIntegral_congr_set he]
  exact ENNReal.ofReal_le_ofReal (h _ b hS hb hv)

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ}

/-- An antitone radial density has ball superlevels, up to null spheres,
without any assumption of continuity or strict radial decrease. -/
theorem layers_radial {g : E d → ℝ} [IsProbabilityMeasure (dens g)]
    (hd : 1 ≤ d) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hm : ∀ x y : E d, ‖x‖ ≤ ‖y‖ → g y ≤ g x) : Layers g g := by
  have hprob := measure_univ (μ := dens g)
  rw [dens,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hprob
  have hi : Integrable g := integrable_of_integral_eq_one (by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg.aestronglyMeasurable,
      hprob,ENNReal.toReal_one])
  intro s hs
  let S := {x | s < g x}
  have hfin : volume S < ⊤ := hi.measure_gt_lt_top hs
  by_cases hne : S.Nonempty
  · let T := (fun x : E d => ‖x‖) '' S
    have hne' : T.Nonempty := hne.image _
    have hb : BddAbove T := by
      let u := volume.real S + 1
      have hu : 0 < u := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
      refine ⟨rad d 1 u,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      by_contra! hlt
      have hsub : Metric.ball (0 : E d) (rad d 1 u) ⊆ S := by
        intro y hy
        rw [Metric.mem_ball,dist_zero_right] at hy
        exact lt_of_lt_of_le hx (hm y x (hy.trans hlt).le)
      have hv := measureReal_mono hsub hfin.ne
      have he : vol d (rad d 1 u) = u := by simpa using rad_vol hd Nat.one_pos hu
      rw [vol_center, he] at hv
      exact (lt_add_one _).not_ge hv
    have hb0 : 0 ≤ sSup T := Real.sSup_nonneg (by
      rintro _ ⟨x,_,rfl⟩
      exact norm_nonneg x)
    have hnonempty : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have hae : ∀ᵐ x : E d ∂volume, dist x 0 ≠ sSup T := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_sphere volume (0 : E d) (sSup T)
    have heq : S =ᵐ[volume] Metric.ball (0 : E d) (sSup T) := by
      filter_upwards [hae] with x hx
      change (x ∈ S) = (x ∈ Metric.ball (0 : E d) (sSup T))
      rw [dist_zero_right] at hx
      rw [Metric.mem_ball,dist_zero_right]
      apply propext
      constructor
      · intro h
        exact lt_of_le_of_ne (le_csSup hb ⟨x,h,rfl⟩) hx
      · intro h
        obtain ⟨_,⟨y,hy,rfl⟩,hxy⟩ := (lt_csSup_iff hb hne').mp h
        exact lt_of_lt_of_le hy (hm x y hxy.le)
    exact ⟨sSup T,hb0,measure_congr heq,heq⟩
  have heq := Set.not_nonempty_iff_eq_empty.mp hne
  unfold S at heq
  refine ⟨0,le_rfl,?_,?_⟩
  · rw [Metric.ball_zero,heq]
  · rw [Metric.ball_zero,heq]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {b : ℝ}

/-- Centered spherical Gaussian with coordinate variance 1/(2b) for b>0. -/
def sphereDensity (b : ℝ) (x : E d) : ℝ :=
  ((√(π / b))^d)⁻¹ * exp (-b * ‖x‖ ^ 2)

lemma sphereDensity_meas (d : ℕ) (b : ℝ) : Measurable (sphereDensity (d:=d) b) := by
  unfold sphereDensity
  fun_prop

lemma sphereDensity_nn (b : ℝ) (x : E d) : 0 ≤ sphereDensity b x := by
  unfold sphereDensity
  positivity

lemma sphereDensity_mono (hb : 0 < b) (x y : E d) (h : ‖x‖ ≤ ‖y‖) :
    sphereDensity b y ≤ sphereDensity b x := by
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (neg_nonpos.mpr hb.le))) (by positivity)

theorem sphereDensity_prob (d : ℕ) (hb : 0 < b) :
    IsProbabilityMeasure (dens (sphereDensity (d:=d) b)) := by
  have he (x : E d) : exp (-b * ‖x‖ ^ 2) = ∏ i, exp (-b * x i ^ 2) := by
    simp only [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs, Finset.mul_sum]
  have h : (∫ x : E d, sphereDensity b x) = 1 := by
    unfold sphereDensity
    rw [integral_const_mul]
    simp_rw [he]
    rw [Budget.vol_prod_eq (m:=d) (fun _ x => exp (-b * x ^ 2))]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (by positivity)
  constructor
  rw [dens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one h)
      (ae_of_all _ (sphereDensity_nn b)), h, ENNReal.ofReal_one]

theorem sphereDensity_layers (hd : 1 ≤ d) (hb : 0 < b) :
    Layers (sphereDensity (d:=d) b) (sphereDensity b) := by
  letI := sphereDensity_prob d hb
  exact layers_radial hd (sphereDensity_meas d b) (sphereDensity_nn b) (sphereDensity_mono hb)

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw


/-- Rewrite the entropy budget as a lower bound on the power norm. -/
theorem mass_le {q R : ℝ} (hq : 1 < q) {ι : Type*} (m : ι → ℝ)
    (_hm : ∀ i, 0 ≤ m i) (_hs : Summable (fun i => (m i)^q))
    (hs' : 0 < ∑' i, (m i)^q) (hR : -log (∑' i, (m i)^q)/(q-1) ≤ R) :
    mass q R ≤ (∑' i, (m i)^q)^q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [mass,Real.rpow_def_of_pos hs',Real.exp_le_exp,← div_eq_mul_inv]
  rw [le_div_iff₀ hq0]
  have h1 := (div_le_iff₀ (sub_pos.mpr hq)).mp hR
  rw [neg_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hq0.ne']
  linarith only [h1]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p : ℝ} {μ : Measure (E d)}

lemma bump_prob [IsProbabilityMeasure μ] (hp : 0 < p) (c : ℝ) (v : E d) :
    Integrable (bump p c v) μ := by
  have hm : Continuous (bump p c v) := by
    unfold bump
    fun_prop (disch := positivity)
  refine Integrable.of_bound hm.aestronglyMeasurable (max c 0) (ae_of_all _ fun x => ?_)
  rw [bump, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_self _ (Real.rpow_nonneg dist_nonneg _)) le_rfl

lemma reward_int [IsProbabilityMeasure μ] {g : E d → E d} (hp : 0 < p) (hg : Measurable g)
    (c : ℝ) (s : Finset (E d)) (w : E d → ℝ) : Integrable (reward p c g s w) μ := by
  unfold reward
  exact integrable_finset_sum s (fun i _ =>
    (bump_prob hp (c*w i) i).indicator (measurableSet_eq_fun hg measurable_const))

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

private lemma paid_atom [IsProbabilityMeasure μ] {g : E d → E d}
    (hg : Measurable g) (hq : 1 < q) (h : mass q R ≤ μ.real {x | g x = 0}) :
    -log (∑' y, (μ.real {x | g x = y})^q)/(q-1) ≤ R := by
  have hq' := zero_lt_one.trans hq
  have hm : 0 < mass q R := exp_pos _
  have H := Real.log_le_log (Real.rpow_pos_of_pos hm q)
    ((Real.rpow_le_rpow hm.le h hq'.le).trans
      ((atom_sum (μ:=μ) hg hq).le_tsum 0 (fun _ _ => Real.rpow_nonneg measureReal_nonneg _)))
  rw [Real.log_rpow hm,mass,Real.log_exp] at H
  rw [div_le_iff₀ (sub_pos.mpr hq)]
  apply (neg_le_neg H).trans
  field_simp
  exact le_of_eq (by ring)

/-- A Borel reconstruction equal to zero on the chosen ball and uniformly
accurate off it. No moment assumption on the original source is needed. -/
private lemma nearest {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ g : E d → E d, Measurable g ∧ (range g).Countable ∧
      (∀ x ∈ Metric.closedBall 0 r, g x = 0) ∧
      ∀ x ∉ Metric.closedBall 0 r, dist x (g x) < ε := by
  classical
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq (E d)
  have hit (x : E d) : ∃ n : ℕ, dist x (v n) < ε := hv.exists_dist_lt x hε
  let i := fun x => Nat.find (hit x)
  have hi : Measurable i := measurable_find hit (fun _ =>
    measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  let g := fun x => if x ∈ Metric.closedBall (0 : E d) r then 0 else v (i x)
  refine ⟨g,Measurable.ite measurableSet_closedBall measurable_const
    ((measurable_of_countable v).comp hi),?_,?_,?_⟩
  · refine ((countable_range v).insert 0).mono ?_
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ Metric.closedBall (0 : E d) r
    · exact Or.inl (if_pos hx)
    exact Or.inr ⟨i x,(if_neg hx).symm⟩
  · intro x hx
    exact if_pos hx
  intro x hx
  simp only [g,if_neg hx]
  exact Nat.find_spec (hit x)

/-- Single retained atom of exact mass, all residual outputs countable.
The comparison is at the infimum, without an attainment claim. -/
theorem upper [IsProbabilityMeasure μ] (hp : 0 < p) (hq : 1 < q) (hr : 0 < r)
    (hm : μ.real (Metric.closedBall 0 r) = mass q R) :
    (costs μ p q R).Nonempty ∧ sInf (costs μ p q R) ≤ moment μ p r := by
  have aux (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ costs μ p q R, z ≤ moment μ p r + ε := by
    obtain ⟨g,hg,hc,hinside,houtside⟩ := nearest (d:=d) (Real.rpow_pos_of_pos hε p⁻¹) r
    let A := Metric.closedBall (0 : E d) r
    have hA : MeasurableSet A := measurableSet_closedBall
    let f := fun x : E d => dist x 0 ^ p
    have hi : Integrable (A.indicator f) μ := by
      apply (integrable_indicator_iff hA).mpr
      exact (show Continuous f from
        (continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr hp.le)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 r)
    have hle (x : E d) : dist x (g x) ^ p ≤ A.indicator f x + ε := by
      by_cases hx : x ∈ A
      · rw [hinside x hx,indicator_of_mem hx]
        exact le_add_of_nonneg_right hε.le
      rw [indicator_of_notMem hx,zero_add]
      exact (Real.rpow_le_rpow dist_nonneg (houtside x hx).le hp.le).trans_eq
        (Real.rpow_inv_rpow hε.le hp.ne')
    have hI := hi.add (integrable_const ε)
    have hIg : Integrable (fun x => dist x (g x)^p) μ := by
      refine hI.mono' ((measurable_id.dist hg).pow_const p).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      exact hle x
    have hmass : mass q R ≤ μ.real {x | g x = 0} := by
      rw [← hm]
      exact measureReal_mono (fun x hx => hinside x hx)
    refine ⟨_,⟨g,hg,hc,hIg,paid_atom hg hq hmass,rfl⟩,?_⟩
    refine (integral_mono hIg hI hle).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const _),integral_indicator hA,integral_const,
      measureReal_univ_eq_one,one_smul]
    rfl
  obtain ⟨z,hz,_⟩ := aux r hr
  refine ⟨⟨z,hz⟩,le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨y,hy,hε'⟩ := aux ε hε
  have hb : BddBelow (costs μ p q R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _
  exact (csInf_le hb hy).trans hε'

private lemma dist_ne_ae {g : E d → ℝ} (hd : 1 ≤ d) (r : ℝ) :
    ∀ᵐ x ∂dens g, dist x 0 ≠ r := by
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h : dens g ≪ volume := withDensity_absolutelyContinuous _ _
  refine h.ae_le ?_
  change ∀ᵐ x ∂(volume : Measure (E d)), dist x 0 ≠ r
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_sphere volume (0 : E d) r

private def mark (r : ℝ) : E d → ℝ := (Metric.closedBall 0 r).indicator (fun _ => (1:ℝ))

private lemma mark_lim [IsProbabilityMeasure μ] {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : E d → ℝ} (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => mark r x) l (𝓝 (f x))) :
    Tendsto (fun r => μ.real (Metric.closedBall 0 r)) l (𝓝 (∫ x, f x ∂μ)) := by
  have hm (r : ℝ) : AEStronglyMeasurable (mark r) μ :=
    (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable
  have hb (r : ℝ) : ∀ᵐ x ∂μ, ‖mark r x‖ ≤ 1 := by
    filter_upwards with x
    by_cases h : x ∈ Metric.closedBall (0 : E d) r
    · rw [mark,indicator_of_mem h,norm_one]
    rw [mark,indicator_of_notMem h,norm_zero]; exact zero_le_one
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const _) hlim
  simpa only [mark,integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul,mul_one] using ht

lemma center_continuous {g : E d → ℝ} [IsProbabilityMeasure (dens g)] (hd : 1 ≤ d) :
    Continuous (fun r => (dens g).real (Metric.closedBall 0 r)) := by
  rw [continuous_iff_continuousAt]
  intro r
  have ht : ∀ᵐ x ∂dens g, Tendsto (fun s => mark s x) (𝓝 r) (𝓝 (mark r x)) := by
    filter_upwards [dist_ne_ae hd r] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · rw [mark,indicator_of_mem (Metric.mem_closedBall.mpr h.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_nhds h] with s hs
      exact (indicator_of_mem (Metric.mem_closedBall.mpr hs.le) (fun _ => (1:ℝ))).symm
    · have hn : x ∉ Metric.closedBall 0 r := mt Metric.mem_closedBall.mp h.not_ge
      rw [mark,indicator_of_notMem hn]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_nhds h] with s hs
      exact (indicator_of_notMem (mt Metric.mem_closedBall.mp hs.not_ge) (fun _ => (1:ℝ))).symm
  have hh := mark_lim (f:=mark r) ht
  rw [mark,integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one] at hh
  exact hh

/-- Null spheres give continuity for arbitrary densities, even when radial
support has gaps. Strict mass monotonicity is never assumed. -/
theorem select {g : E d → ℝ} [IsProbabilityMeasure (dens g)] (hd : 1 ≤ d)
    (hq : 1 < q) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ (dens g).real (Metric.closedBall 0 r) = mass q R := by
  have hq' := zero_lt_one.trans hq
  have hqt := sub_pos.mpr hq
  have hmid : mass q R < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hpos : 0 < mass q R := exp_pos _
  have ht : ∀ᵐ x ∂dens g, Tendsto (fun s => mark s x) atTop (𝓝 (1:ℝ)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (dist x 0)] with s hs
    exact (indicator_of_mem (Metric.mem_closedBall.mpr hs) (fun _ => (1:ℝ))).symm
  have hh := mark_lim (f:=fun _ => (1:ℝ)) ht
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hh
  obtain ⟨b,hb,hm⟩ := ((eventually_ge_atTop 0).and (hh.eventually_const_lt hmid)).exists
  have h0 : (dens g).real (Metric.closedBall 0 0) = 0 := by
    have he : Metric.closedBall 0 0 =ᵐ[dens g] (∅ : Set (E d)) := by
      filter_upwards [dist_ne_ae hd 0] with x hx
      change (x ∈ Metric.closedBall 0 0) = (x ∈ (∅ : Set (E d)))
      exact propext (iff_of_false (mt Metric.mem_closedBall.mp
        (lt_of_le_of_ne dist_nonneg hx.symm).not_ge) (notMem_empty _))
    rw [measureReal_congr he,measureReal_empty]
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hb (center_continuous (g:=g) hd).continuousOn
    (show mass q R ∈ Icc _ _ from ⟨h0.le.trans hpos.le,hm.le⟩)
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,hr'⟩
  intro he
  subst r
  exact hpos.ne (h0.symm.trans hr')

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

/-- At the chosen mass the truncated potential and the retained moment
sum exactly to the supporting linear term. The boundary causes no error. -/
theorem dual_eq [IsProbabilityMeasure ν] (hp : 0 < p) (hr : 0 < r)
    (hm : ν.real (Metric.closedBall 0 r) = mass q R) :
    (r^p) * mass q R = (∫ x, bump p (r^p) (0 : E d) x ∂ν) + moment ν p r := by
  let A := Metric.closedBall (0 : E d) r
  have he : bump p (r^p) (0 : E d) = A.indicator (fun x => r^p - dist x 0 ^ p) := by
    ext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,bump]
      exact max_eq_left (sub_nonneg.mpr (Real.rpow_le_rpow dist_nonneg
        (Metric.mem_closedBall.mp hx) hp.le))
    rw [indicator_of_notMem hx,bump]
    exact max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow hr.le
      (le_of_not_ge (mt Metric.mem_closedBall.mpr hx)) hp.le))
  have hi : IntegrableOn (fun x : E d => dist x 0 ^ p) A ν :=
    (show Continuous (fun x : E d => dist x 0 ^ p) from
      (continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr hp.le)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)
  rw [he, integral_indicator (show MeasurableSet A from measurableSet_closedBall),
    integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul]
  unfold moment A
  rw [sub_add_cancel,hm,mul_comm]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

variable {f g : E d → ℝ} [IsProbabilityMeasure (dens f)] [IsProbabilityMeasure (dens g)]

lemma compare_density (hd : 1 ≤ d) (hp : 0 < p) (hc : 0 ≤ c)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hl : Layers f g) {l : E d → E d} (hm : Measurable l)
    {s : Finset (E d)} {w : E d → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (hn : (∑ i ∈ s, (w i)^(1+(d:ℝ)/p)) ≤ 1) :
    (∫ x, reward p c l s w x ∂dens f) ≤ ∫ x, bump p c (0:E d) x ∂dens g :=
  transfer hf hg hf0 hg0 hl (rw_borel hp hm _ _ _) (bump_borel hp _ _) (rw_nn _ _ _ _ _)
    (bump_pospart _ _ _) (reward_int hp hm _ _ _) (bump_prob hp _ _)
    (compare_set hd hp hm hw hn hc) (rw_volume hp hm _ _ _) (bump_int hp _ _)

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

def normMass (μ : Measure (E d)) (l : E d → E d) (b : ℝ) :=
  (∑' i, (μ.real {x | l x = i})^b)^b⁻¹

def coeff (μ : Measure (E d)) (l : E d → E d) (a : ℝ) (i : E d) :=
  (μ.real {x | l x = i} / normMass μ l (1+a))^a

def residual (μ : Measure (E d)) (l : E d → E d) (p c : ℝ) (x : E d) :=
  max (dist x (l x)^p - c * coeff μ l (p/d) (l x)) 0

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

variable {l : E d → E d}

lemma dual_weight [IsProbabilityMeasure μ] (hd : 1 ≤ d) (hp : 0 < p)
    (hl : Measurable l) (hl' : (range l).Countable) :
    let w := coeff μ l (p/d)
    let m := fun i => μ.real {x | l x = i}
    let N := normMass μ l (1+p/d)
    0 < N ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
    (∀ s : Finset (E d), (∑ i ∈ s, (w i)^(1+(d:ℝ)/p)) ≤ 1) ∧
    HasSum (fun i => w i * m i) N := by
  intro w m N
  let a := p/d
  have ha : 0 < a := by unfold a; positivity
  have hb : 1 < 1+a := lt_add_of_pos_right _ ha
  have hb' := zero_lt_one.trans hb
  obtain ⟨hs,hpos⟩ := output_sum (μ:=μ) hl hl' hb
  have hN : 0 < N := rpow_pos_of_pos hpos _
  have hn : N^(1+a) = ∑' i, (m i)^(1+a) := Real.rpow_inv_rpow hpos.le hb'.ne'
  have hm (i) : 0 ≤ m i := measureReal_nonneg
  have hle (i) : m i ≤ N := by
    rw [← Real.rpow_le_rpow_iff (hm i) hN.le hb',hn]
    exact hs.le_tsum i (fun _ _ => rpow_nonneg measureReal_nonneg _)
  have h0 (i) := div_nonneg (hm i) hN.le
  refine ⟨hN,fun i => ⟨Real.rpow_nonneg (h0 i) _,Real.rpow_le_one (h0 i)
    ((div_le_one hN).mpr (hle i)) ha.le⟩,?_,?_⟩

  · intro s
    have he (i) : (w i)^(1+(d:ℝ)/p) = (m i)^(1+a) / N^(1+a) := by
      change ((m i/N)^a)^(1+(d:ℝ)/p) = _
      rw [← Real.rpow_mul (h0 i),show a*(1+(d:ℝ)/p)=1+a by unfold a; field_simp; ring,
        Real.div_rpow (hm i) hN.le]
    simp_rw [he]
    rw [← Finset.sum_div,div_le_one (rpow_pos_of_pos hN _),hn]
    exact hs.sum_le_tsum _ (fun _ _ => rpow_nonneg measureReal_nonneg _)
  · have he (i) : w i * m i = (m i)^(1+a) / N^a := by
      change (m i/N)^a*m i = _
      rw [Real.div_rpow (hm i) hN.le,Real.rpow_add_of_nonneg (hm i) zero_le_one ha.le,
        Real.rpow_one,div_mul_eq_mul_div,mul_comm]
    simp_rw [he]
    have h := hs.hasSum.div_const (N^a)
    have heq : (∑' i, (m i)^(1+a))/N^a = N := by
      rw [← hn,Real.rpow_add hN,rpow_one,mul_div_cancel_right₀ _ (rpow_pos_of_pos hN a).ne']
    unfold m at heq
    rw [heq] at h
    exact h
end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p c : ℝ} {μ : Measure (E d)}

private lemma residual_bound {l : E d → E d} (hc : 0 ≤ c) (x : E d) :
    residual μ l p c x ≤ dist x (l x) ^ p := by
  have hn : 0 ≤ normMass μ l (1+p/d) :=
    Real.rpow_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg measureReal_nonneg _) _
  have hw : 0 ≤ coeff μ l (p/d) (l x) :=
    Real.rpow_nonneg (div_nonneg measureReal_nonneg hn) _
  exact max_le (sub_le_self _ (mul_nonneg hc hw)) (Real.rpow_nonneg dist_nonneg _)

/-- The fiber mass is measurable by taking sections of the coincidence set.
The range can be uncountable for this integrability assertion. -/
lemma residual_int [IsProbabilityMeasure μ] {l : E d → E d}
    (_hp : 0 < p) (hl : Measurable l) (hi : Integrable (fun x => dist x (l x)^p) μ)
    (hc : 0 ≤ c) : Integrable (residual μ l p c) μ := by
  have hs : MeasurableSet {z : E d × E d | l z.2 = l z.1} :=
    measurableSet_eq_fun (hl.comp measurable_snd) (hl.comp measurable_fst)
  have hf : Measurable (fun x => μ.real {y | l y = l x}) :=
    (measurable_measure_prodMk_left (ν:=μ) hs).ennreal_toReal
  have hw : Measurable (fun x => coeff μ l (p/d) (l x)) :=
    (hf.div_const _).pow_const _
  have hr : Measurable (residual μ l p c) :=
    (((measurable_id.dist hl).pow_const p).sub (hw.const_mul c)).max measurable_const
  refine hi.mono' hr.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ residual μ l p c x from le_max_right _ _)]
  exact residual_bound hc x

/-- The uncharged part of the cost survives even when only a finite set of
output symbols is included in the dual test. -/
theorem charge_residual [IsProbabilityMeasure μ] {l : E d → E d}
    (hp : 0 < p) (hl : Measurable l) (_hl' : (range l).Countable)
    (hi : Integrable (fun x => dist x (l x)^p) μ)
    (hc : 0 ≤ c) (s : Finset (E d)) :
    let w := coeff μ l (p/d)
    c * (∑ i ∈ s, w i * μ.real {x | l x = i}) + (∫ x, residual μ l p c x ∂μ) ≤
    (∫ x, dist x (l x)^p ∂μ) + ∫ x, reward p c l s w x ∂μ := by
  intro w
  let L (i : E d) := {y | l y = i}.indicator (fun _ => c * w i)
  have hm (i : E d) : MeasurableSet {y | l y = i} := measurableSet_eq_fun hl measurable_const
  have hiL (i : E d) (_ : i ∈ s) : Integrable (L i) μ :=
    (integrable_const _).indicator (hm i)
  have he : (∫ x, ∑ i ∈ s, L i x ∂μ) = c * (∑ i ∈ s, w i * μ.real {x | l x = i}) := by
    rw [integral_finset_sum s hiL,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold L
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]
    ring
  have hir := residual_int hp hl hi hc
  rw [← he,← integral_add (integrable_finset_sum s hiL) hir,← integral_add hi (reward_int hp hl c s w)]
  apply integral_mono ((integrable_finset_sum s hiL).add hir) (hi.add (reward_int hp hl c s w))
  intro x
  dsimp only [Pi.add_apply,reward,L]
  by_cases hx : l x ∈ s
  · rw [Finset.sum_eq_single_of_mem (l x) hx (fun i _ h =>
      indicator_of_notMem (show x ∉ {y | l y = i} from Ne.symm h) _),
      Finset.sum_eq_single_of_mem (l x) hx (fun i _ h =>
      indicator_of_notMem (show x ∉ {y | l y = i} from Ne.symm h) _),
      indicator_of_mem (show x ∈ {y | l y = l x} from rfl),
      indicator_of_mem (show x ∈ {y | l y = l x} from rfl),bump]
    change c * w (l x) + max (dist x (l x)^p - c * w (l x)) 0 ≤
      dist x (l x)^p + max (c * w (l x) - dist x (l x)^p) 0
    rw [add_max,add_max,add_sub_cancel,add_sub_cancel,add_zero,add_zero,max_comm]
  have hnot (i : E d) (hi' : i ∈ s) : x ∉ {y | l y = i} := by
    intro h
    exact hx ((show l x = i from h).symm ▸ hi')
  rw [Finset.sum_eq_zero (fun i hi' => indicator_of_notMem (hnot i hi') _),
    Finset.sum_eq_zero (fun i hi' => indicator_of_notMem (hnot i hi') _),zero_add,add_zero]
  exact residual_bound hc x

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw

private lemma strict_fiber {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {l : E d → E d} (hc : (range l).Countable)
    {A : Set (E d)} (ha : 0 < μ.real A) :
    ∃ i, 0 < μ.real {x | l x = i} ∧ (A ∩ {x | l x = i}).Nonempty := by
  letI := hc.to_subtype
  have he : (⋃ y : range l, A ∩ {x | l x = y.val}) = A := by
    apply Set.Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    exact fun x hx => mem_iUnion.mpr ⟨⟨l x,mem_range_self x⟩,hx,rfl⟩
  have hu : μ (⋃ y : range l, A ∩ {x | l x = y.val}) ≠ 0 := by
    rw [he]
    exact fun h => ha.ne' (by rw [measureReal_def,h,ENNReal.toReal_zero])
  obtain ⟨i,hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hu
  exact ⟨i.val,(ENNReal.toReal_pos hi.ne' (measure_ne_top μ _)).trans_le
    (measureReal_mono inter_subset_right),nonempty_of_measure_ne_zero hi.ne'⟩

/-- A countable probability output cannot attain the critical norm at the
prescribed mass if the entropy order is strictly higher and the budget positive. -/
theorem strict_mass {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
    {b q R : ℝ} {l : E d → E d} (hm : Measurable l) (hc : (range l).Countable)
    (hb : 1 < b) (hq : b < q) (hR : 0 < R)
    (hpay : -log (∑' i, (μ.real {x | l x = i})^q)/(q-1) ≤ R) :
    mass q R < (∑' i, (μ.real {x | l x = i})^b)^b⁻¹ := by
  classical
  have hq1 := hb.trans hq
  have hb0 := zero_lt_one.trans hb
  have hq0 := zero_lt_one.trans hq1
  have hg := sub_pos.mpr hq
  let m (i : E d) := μ.real {x | l x = i}
  have hn (i : E d) : 0 ≤ m i := measureReal_nonneg
  obtain ⟨sb,pb⟩ := output_sum (μ:=μ) hm hc hb
  obtain ⟨sq,pq⟩ := output_sum (μ:=μ) hm hc hq1
  change Summable (fun i => m i ^ b) at sb
  change Summable (fun i => m i ^ q) at sq
  let N := (∑' i, m i ^ b)^b⁻¹
  have hN : 0 < N := Real.rpow_pos_of_pos pb _
  have he : N^b = ∑' i, m i ^ b := Real.rpow_inv_rpow pb.le hb0.ne'
  have hle (i : E d) : m i ≤ N := by
    apply (Real.rpow_le_rpow_iff (hn i) hN.le hb0).mp
    rw [he]
    exact sb.le_tsum i (fun j _ => Real.rpow_nonneg (hn j) _)
  have hmass := mass_le hq1 m hn sq pq hpay
  by_contra! h
  have hu : mass q R < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (div_pos (sub_pos.mpr hq1) hq0) hR))
  have hN1 : N < 1 := h.trans_lt hu
  obtain ⟨i,hi,_⟩ := strict_fiber (μ:=μ) (A:=univ) hc (by rw [measureReal_univ_eq_one]; exact zero_lt_one)
  have hcomp : 0 < μ.real {x | l x = i}ᶜ := by
    rw [measureReal_compl (measurableSet_eq_fun hm measurable_const),measureReal_univ_eq_one]
    exact sub_pos.mpr ((hle i).trans_lt hN1)
  obtain ⟨j,hj,x,hxi,hxj⟩ := strict_fiber hc hcomp
  have hij : i ≠ j := fun h => hxi (show l x = i from (show l x = j from hxj).trans h.symm)
  have hlt : m i < N := by
    apply (Real.rpow_lt_rpow_iff (hn i) hN.le hb0).mp
    rw [he]
    have hh := sb.sum_le_tsum {i,j} (fun y _ => Real.rpow_nonneg (hn y) _)
    rw [Finset.sum_pair hij] at hh
    exact (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hj _)).trans_le hh
  have hfactor (y : ℝ) (hy : 0 ≤ y) : y^q = y^b * y^(q-b) := by
    rw [← Real.rpow_add_of_nonneg hy hb0.le hg.le,add_sub_cancel]
  have hstrict : (∑' i, m i^q) < ∑' i, m i^b * N^(q-b) := by
    refine sq.tsum_lt_tsum (i:=i) ?_ ?_ (sb.mul_right _)
    · intro j
      change m j ^ q ≤ m j ^ b * N ^ (q-b)
      rw [hfactor _ (hn j)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn j) (hle j) hg.le)
        (Real.rpow_nonneg (hn j) _)
    · rw [hfactor _ (hn i)]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hn i) hlt hg) (Real.rpow_pos_of_pos hi _)
  rw [sb.tsum_mul_right,← he,← hfactor _ hN.le] at hstrict
  have hh := Real.rpow_lt_rpow pq.le hstrict (inv_pos.mpr hq0)
  rw [Real.rpow_rpow_inv hN.le hq0.ne'] at hh
  exact (hmass.trans_lt hh).not_ge h

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

variable {f g : E d → ℝ} [IsProbabilityMeasure (dens f)] [IsProbabilityMeasure (dens g)]
variable {l : E d → E d}

theorem deficit (hd : 1 ≤ d) (hp : 0 < p)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hl : Layers f g) (hr : 0 < r) (hball : (dens g).real (Metric.closedBall 0 r) = mass q R)
    (hm : Measurable l) (hc : (range l).Countable)
    (hi : Integrable (fun x => dist x (l x)^p) (dens f)) :
    moment (dens g) p r + r^p * (normMass (dens f) l (1+p/d) - mass q R) +
      (∫ x, residual (dens f) l p (r^p) x ∂dens f) ≤ ∫ x, dist x (l x)^p ∂dens f := by
  obtain ⟨_,hw,hn,hs⟩ := dual_weight (μ:=dens f) hd hp hm hc
  have h0 := (rpow_pos_of_pos hr p).le
  have hlim := (hs.const_mul (r^p)).add_const (∫ x, residual (dens f) l p (r^p) x ∂dens f)
  have h : r^p * normMass (dens f) l (1+p/d) +
      (∫ x, residual (dens f) l p (r^p) x ∂dens f) ≤
      (∫ x, dist x (l x)^p ∂dens f) + ∫ x, bump p (r^p) (0:E d) x ∂dens g := by
    apply le_of_tendsto hlim
    refine Eventually.of_forall fun s => ?_
    exact (charge_residual hp hm hc hi h0 s).trans (add_le_add_left
      (compare_density hd hp h0 hf hg hf0 hg0 hl hm (fun i _ => hw i) (hn s)) _)
  linarith only [h,dual_eq hp hr hball]

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

/-- The spherical Gaussian has the same null sets as Lebesgue measure. -/
theorem gauss_ac {b : ℝ} (hb : 0 < b) :
    (volume : Measure (E d)) ≪ dens (sphereDensity b) := by
  intro S hS
  have h := (withDensity_apply_eq_zero (sphereDensity_meas d b).ennreal_ofReal).mp hS
  have ht : {x : E d | ENNReal.ofReal (sphereDensity b x) ≠ 0} = univ := by
    apply eq_univ_of_forall
    intro x
    exact (ENNReal.ofReal_pos.mpr (show 0 < sphereDensity b x by
      unfold sphereDensity; positivity)).ne'
  rwa [ht,univ_inter] at h

private lemma support_volumes {l : E d → E d} (hd : 1 ≤ d) {r N : ℝ} (hr : 0 < r) (hN : 0 < N)
    (hl : Measurable l) (hc : (range l).Countable) :
    let A (i : range l) := {x | l x = i.val}
    let B (i : range l) := Metric.closedBall i.val (r * (μ.real (A i)/N)^((d:ℝ)⁻¹))
    volume (⋃ i, B i) < ⊤ := by
  intro A B
  letI := hc.to_subtype
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij (Subtype.ext ((show l x = i.val from hx).symm.trans hy))
  have hmeas (i : range l) : MeasurableSet (A i) := measurableSet_eq_fun hl measurable_const
  have hsum : ∑' i, μ (A i) = 1 := by
    rw [← measure_iUnion hdis hmeas,show (⋃ i, A i) = univ from
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨l x,mem_range_self x⟩,rfl⟩,measure_univ]
  have hv (i : range l) : volume (B i) =
      ENNReal.ofReal (r^d/N) * μ (A i) * volume (Metric.closedBall (0:E d) 1) := by
    have hn : 0 ≤ μ.real (A i) / N := div_nonneg measureReal_nonneg hN.le
    unfold B
    rw [Measure.addHaar_closedBall' volume i.val (mul_nonneg hr.le (rpow_nonneg hn _)),
      finrank_euclideanSpace_fin,mul_pow,Real.rpow_inv_natCast_pow hn (by omega),
      show r^d*(μ.real (A i)/N) = r^d/N * μ.real (A i) by ring,
      ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (measure_iUnion_le B).trans_lt ?_
  simp_rw [hv]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,hsum,mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- If Lebesgue measure is dominated in the sense of absolute continuity,
a countable decoder cannot cover almost every input within its mass-scaled
radius. The total volume of its assigned balls would be finite. -/
theorem residual_pos (hd : 1 ≤ d) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hfull : (volume : Measure (E d)) ≪ μ) {l : E d → E d}
    (hl : Measurable l) (hc : (range l).Countable) (hN : 0 < normMass μ l (1+p/d))
    (hi : Integrable (residual μ l p (r^p)) μ) :
    0 < ∫ x, residual μ l p (r^p) x ∂μ := by
  let N := normMass μ l (1+p/d)
  let A (i : range l) := {x | l x = i.val}
  let B (i : range l) := Metric.closedBall i.val (r * (μ.real (A i)/N)^((d:ℝ)⁻¹))
  have hn : 0 ≤ residual μ l p (r^p) := fun _ => le_max_right _ _
  by_contra! h
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm h (integral_nonneg hn))
  have hae := he.filter_mono hfull.ae_le
  have hs : (univ : Set (E d)) ≤ᵐ[volume] ⋃ i, B i := by
    filter_upwards [hae] with x hx
    intro _
    let i : range l := ⟨l x,mem_range_self x⟩
    refine mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr ?_⟩
    have hnn : 0 ≤ μ.real (A i)/N := div_nonneg measureReal_nonneg hN.le
    apply (Real.rpow_le_rpow_iff dist_nonneg (mul_nonneg hr.le (rpow_nonneg hnn _)) hp).mp
    rw [Real.mul_rpow hr.le (rpow_nonneg hnn _),← Real.rpow_mul hnn,
      show (d:ℝ)⁻¹*p = p/d by ring]
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)
  have hf := (measure_mono_ae hs).trans_lt (support_volumes (μ:=μ) hd hr hN hl hc)
  let t := (volume : Measure (E d)).real univ + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hh := measureReal_mono (subset_univ (Metric.ball (0:E d) (rad d 1 t))) hf.ne
  have hv : vol d (rad d 1 t) = t := by simpa using rad_vol hd Nat.one_pos ht
  rw [vol_center,hv] at hh
  exact (lt_add_one _).not_ge hh

end BallLaw
end
end

section
open Solid Flat Quant MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace BallLaw
variable {d : ℕ} {p q R r t c : ℝ} {μ ν : Measure (E d)}

theorem mass_lower [IsProbabilityMeasure μ] (hd : 1 ≤ d) (hp : 0 < p) (hq : 1+p/d ≤ q)
    (hR : 0 < R) {l : E d → E d} (hm : Measurable l) (hc : (range l).Countable)
    (hpay : -log (∑' i, (μ.real {x | l x = i})^q)/(q-1) ≤ R) :
    mass q R ≤ normMass μ l (1+p/d) := by
  have hb : 1 < 1+p/d := lt_add_of_pos_right _ (by positivity)
  rcases hq.eq_or_lt with h|h
  · subst q
    have hs := output_sum (μ:=μ) hm hc hb
    exact mass_le hb _ (fun _ => measureReal_nonneg) hs.1 hs.2 hpay
  exact (strict_mass hm hc hb h hR hpay).le

theorem strict_full {f g : E d → ℝ} [IsProbabilityMeasure (dens f)] [IsProbabilityMeasure (dens g)]
    (hd : 1 ≤ d) (hp : 0 < p) (hq : 1+p/d ≤ q) (hR : 0 < R)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hl : Layers f g) (hfull : (volume : Measure (E d)) ≪ dens f)
    (hr : 0 < r) (hball : (dens g).real (Metric.closedBall 0 r) = mass q R)
    {z : ℝ} (hz : z ∈ costs (dens f) p q R) : moment (dens g) p r < z := by
  obtain ⟨l,hm,hc,hi,hpay,rfl⟩ := hz
  have hmass := mass_lower hd hp hq hR hm hc hpay
  have h := deficit hd hp hf hg hf0 hg0 hl hr hball hm hc hi
  have hn := residual_pos hd hp hr hfull hm hc ((exp_pos _).trans_le hmass)
    (residual_int hp hm hi (rpow_pos_of_pos hr p).le)
  exact lt_of_lt_of_le (lt_add_of_le_of_pos
    (le_add_of_nonneg_right (mul_nonneg (rpow_pos_of_pos hr p).le (sub_nonneg.mpr hmass))) hn) h


end BallLaw
end
end

open Solid Flat Quant MeasureTheory Real Filter Set BallLaw
open scoped ENNReal Topology
noncomputable section
namespace Attain

/-- Attainment threshold for a centered spherical Gaussian. -/
theorem gaussian {d : ℕ} {p q b R : ℝ} (hd : 1 ≤ d) (hp : 0 < p) (hq : 1 < q)
    (hR : 0 < R) (hb : 0 < b) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun x => ENNReal.ofReal (((√(π/b))^d)⁻¹ * exp (-b * ‖x‖^2)))
    let D := costs μ p q R
    IsProbabilityMeasure μ ∧ D.Nonempty ∧ BddBelow D ∧ (sInf D ∈ D ↔ q < 1+p/d) := by
  let μ := dens (sphereDensity (d:=d) b)
  letI : IsProbabilityMeasure μ := sphereDensity_prob d hb
  haveI : NeZero d := ⟨by omega⟩
  haveI : NoAtoms μ := by
    have ha : μ ≪ volume := withDensity_absolutelyContinuous _ _
    exact ⟨fun x => ha (measure_singleton x)⟩
  let g := sphereDensity (d:=d) b
  haveI : IsProbabilityMeasure (dens g) := sphereDensity_prob d hb
  obtain ⟨r,hr,hm⟩ := BallLaw.select (g:=g) hd hq hR
  obtain ⟨hne,hu⟩ := BallLaw.upper hp hq hr hm
  refine ⟨sphereDensity_prob d hb,hne,⟨0,?_⟩,?_,fun h => (minimum (μ:=μ) hd hp hq hR h).1⟩
  · rintro _ ⟨_,_,_,_,_,rfl⟩
    exact integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _
  · intro h
    by_contra! hk
    have hg := sphereDensity_meas d b
    have hg0 := sphereDensity_nn (d:=d) b
    exact (strict_full hd hp hk hR hg hg hg0 hg0 (sphereDensity_layers hd hb)
      (gauss_ac hb) hr hm h).not_ge hu

end Attain
end
