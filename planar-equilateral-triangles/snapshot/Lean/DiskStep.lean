import Growth
import Lens
open MeasureTheory Complex Metric Finset Filter
open scoped Classical
noncomputable section
namespace Equi.Grid
open private unitV from Multiplicity

def lensConstant := 2/3 * Real.pi - Real.sqrt 3/2

lemma constant_eq : lensConstant = 2*coefficient*Real.pi := by
  unfold coefficient lensConstant
  have pos := Real.pi_pos
  field_simp
  ring

lemma constant_pos : 0 < lensConstant := by
  unfold lensConstant
  linarith [Real.pi_gt_three, show Real.sqrt 3 / 2 < 1 from D_lt]

lemma constant_bound : lensConstant < 4 := by
  unfold lensConstant
  linarith [Real.sqrt_nonneg 3,Real.pi_lt_four]

lemma coeff_bounds : 0 < coefficient ∧ coefficient < 1 := by
  have pos := constant_pos
  rw [constant_eq] at pos
  constructor
  · by_contra! h
    exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le)
  · unfold coefficient
    have : 0 < Real.sqrt 3 / (4*Real.pi) := by positivity
    linarith

def LensBound := ∀ {R : ℝ}, 0 < R → ∀ {z : ℂ}, ‖z‖ = R →
    lensConstant * R^2 ≤ volume.real (ball (0:ℂ) R ∩ ball z R)

/-- Translate a slightly smaller lens by half the displacement of the centers.
Rounding to the lattice moves each point by strictly less than two. -/
theorem lensStep (input : LensBound) {S : Finset ℂ} {z : ℂ}
    (hs : initial (insert z S)) (hz : 4 < ‖z‖) :
    lensConstant * (‖z‖-4)^2 ≤ ((earlier S z).card:ℝ)*D := by
  let w := v*z
  let R := ‖z‖-4
  let a := w / (‖z‖:ℂ)
  have rp : 0 < R := by unfold R; linarith
  have unit : ‖a‖ = 1 := by
    unfold a w
    rw [norm_div,norm_mul,unitV,one_mul,Complex.norm_of_nonneg (norm_nonneg z),
      div_self (show ‖z‖ ≠ 0 by linarith)]
  let d := (R:ℂ)*a
  have eq : ‖d‖ = R := by
    rw [show d = (R:ℂ)*a from rfl,norm_mul,unit,Complex.norm_of_nonneg rp.le,mul_one]
  let t := (2:ℂ)*a
  have ht : ‖t‖ = 2 := by simp [t,unit]
  have align : w = d+t+t := by
    have iden : (‖z‖:ℂ)*a = w := by
      unfold a
      rw [mul_div_cancel₀ _ (by exact_mod_cast (show ‖z‖ ≠ 0 by linarith))]
    unfold d t R
    push_cast
    linear_combination -iden
  let A := tiles (earlier S z)
  have sub : ball (0:ℂ) R ∩ ball d R ⊆ (fun x => x+t) ⁻¹' A := by
    intro x hx
    obtain ⟨y,hy,mem⟩ := tiling (x+t)
    have near := cell_close mem
    rw [norm_sub_rev] at near
    have left : ‖x‖ < R := by simpa [mem_ball] using hx.1
    have right : ‖x-d‖ < R := by simpa [mem_ball, dist_eq_norm] using hx.2
    have u : ‖y‖ < ‖z‖ := by
      have e := norm_add_le (y-(x+t)) (x+t)
      rw [sub_add_cancel] at e
      unfold R at left
      linarith [norm_add_le x t]
    have a2 : ‖y-v*z‖ < ‖z‖ := by
      change ‖y-w‖ < ‖z‖
      have e := norm_add_le (y-(x+t)) ((x-d)-t)
      rw [show y-(x+t)+((x-d)-t) = y-w from by rw [align]; ring] at e
      unfold R at right
      linarith [norm_sub_le (x-d) t]
    exact Set.mem_iUnion₂.mpr ⟨y,mem_filter.mpr ⟨prior hs hy u,u,a2⟩,mem⟩
  have h := measure_mono (μ:=volume) sub
  have lat : ∀ x ∈ earlier S z, lattice x :=
    fun x hx => hs.1 _ (mem_insert_of_mem (mem_filter.mp hx).1)
  rw [measure_preimage_add_right,show A = tiles (earlier S z) from rfl,area _ lat] at h
  have m := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) D_pos.le)] at m
  exact (input rp eq).trans m

private lemma error_bound {e r : ℝ} (he : 0 < e) (hr : 0 ≤ r) :
    lensConstant*(12*r+4) ≤ e*Real.pi*(r+2)^2 + D*(1200/e+40) := by
  have small : 48*r ≤ e*r^2 + 576/e := by
    field_simp
    nlinarith [sq_nonneg (e*r-24)]
  have cost : 576/e+16 ≤ D*(1200/e+40) := by
    have d : 1/2 ≤ D := by
      unfold D
      nlinarith [Equi.sq,Real.sqrt_nonneg 3]
    have m := mul_le_mul_of_nonneg_right d (show 0 ≤ 1200/e+40 by positivity)
    apply le_trans _ m
    field_simp
    linarith
  have t := mul_le_mul_of_nonneg_right constant_bound.le (show 0 ≤ 12*r+4 by positivity)
  have p : e*r^2 ≤ e*Real.pi*(r+2)^2 := by
    calc
      _ ≤ e*(r+2)^2 := by gcongr; linarith
      _ ≤ _ := by gcongr; nlinarith [Real.pi_gt_three]
  linarith

theorem stepLower (input : LensBound) {e : ℝ} (he : 0 < e) (he' : e ≤ coefficient)
    {S : Finset ℂ} (hs : initial S) {z : ℂ} (hz : lattice z) (nz : z ∉ S)
    (hs' : initial (insert z S)) :
    (2*coefficient-e)*S.card ≤ ((earlier S z).card:ℝ) + (1200/e+40) := by
  have h : lensConstant*(‖z‖^2-8*‖z‖) ≤ ((earlier S z).card:ℝ)*D := by
    by_cases r : 4 < ‖z‖
    · exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) constant_pos.le)
        (lensStep input hs' r)
    · have lo := mul_nonpos_of_nonneg_of_nonpos constant_pos.le
        (show ‖z‖^2-8*‖z‖ ≤ 0 by nlinarith [norm_nonneg z])
      exact lo.trans (mul_nonneg (by positivity) D_pos.le)
  have u := upper S hs.1 (norm_nonneg z) (hs.2 z hz nz)
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*coefficient-e by linarith)
  apply le_of_mul_le_mul_right _ D_pos
  have t := error_bound he (norm_nonneg z)
  rw [constant_eq] at h t
  linarith only [t,v,h]

theorem inductiveBound (input : LensBound) {e : ℝ} (he : 0 < e) (he' : e ≤ coefficient)
    (n : ℕ) : ∃ S : Finset ℂ, initial S ∧ S.card = n ∧
       (coefficient-e/2)*(n:ℝ)^2 ≤ ((triangles S).card:ℝ) + (1200/e+41)*n := by
  induction n with
  | zero =>
    refine ⟨∅,⟨by simp,by simp⟩,rfl,?_⟩
    simp
  | succ n ih =>
    obtain ⟨S,hs,card,b⟩ := ih
    obtain ⟨z,hz,nz,hs'⟩ := nextSite hs
    refine ⟨insert z S,hs',by rw [card_insert_of_notMem nz,card],?_⟩
    have gain := stepLower input he he' hs hz nz hs'
    rw [card] at gain
    have inc := growth hs' nz
    have inc' : ((triangles S).card:ℝ) + (earlier S z).card ≤ (triangles (insert z S)).card :=
      by exact_mod_cast inc
    push_cast
    linarith only [b,gain,inc',he,coeff_bounds.2]

theorem diskLower_of_lens (input : LensBound) : DiskLower := by
  intro e he
  let δ := min e coefficient
  have pos : 0 < δ := lt_min he coeff_bounds.1
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(1200/δ+41)/δ)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨S,_,card,b⟩ := inductiveBound input pos (min_le_right _ _) n
  refine ⟨S,card,?_⟩
  have h : 2*(1200/δ+41) ≤ (n:ℝ)*δ :=
    (div_le_iff₀ pos).mp (le_trans hN.le (by exact_mod_cast hn))
  have small := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)
  have cut := mul_le_mul_of_nonneg_right (show δ ≤ e from min_le_left _ _) (sq_nonneg (n:ℝ))
  linarith only [cut,small,b]

theorem checkedLens : LensBound := by
  intro R h z h'
  exact Equi.lensLower h h'

/-- The lattice lower estimate holds without any external hypothesis. -/
theorem diskLower : DiskLower := diskLower_of_lens checkedLens

theorem limit_of_upper (shao : ShaoCaps) :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) := conjectureOne shao diskLower
end Equi.Grid
