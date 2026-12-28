import Multiplicity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open MeasureTheory Complex Metric Finset
open scoped Classical
noncomputable section
namespace Equi.Grid

def D : ℝ := Real.sqrt 3 / 2
theorem D_pos : 0 < D := by unfold D; positivity
theorem D_lt : D < 1 := by unfold D; nlinarith [Equi.sq]

def site (a b : ℤ) := (a:ℂ)+b*v
def lattice (x : ℂ) := ∃ a b : ℤ, site a b = x
def cell (x : ℂ) : Set ℂ := measurableEquivRealProd ⁻¹'
  ((Set.Ico x.re (x.re+1)) ×ˢ (Set.Ico x.im (x.im+D)))

theorem cell_measurable (x : ℂ) : MeasurableSet (cell x) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage measurableEquivRealProd.measurable

theorem cell_size (x : ℂ) : volume (cell x) = ENNReal.ofReal D := by
  unfold cell
  rw [volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

lemma cell_iff {x w : ℂ} : w ∈ cell x ↔
    (x.re ≤ w.re ∧ w.re < x.re+1) ∧ (x.im ≤ w.im ∧ w.im < x.im+D) := Iff.rfl

theorem cell_close {x w : ℂ} (h : w ∈ cell x) : ‖w-x‖ < 2 := by
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  rw [sub_re,sub_im,abs_of_nonneg (sub_nonneg.mpr (cell_iff.mp h).1.1),
    abs_of_nonneg (sub_nonneg.mpr (cell_iff.mp h).2.1)]
  linarith [(cell_iff.mp h).1.2,(cell_iff.mp h).2.2,D_lt]

theorem site_re (a b : ℤ) : (site a b).re = a + (b:ℝ)/2 := by
  simp [site,v]; ring
theorem site_im (a b : ℤ) : (site a b).im = (b:ℝ)*D := by
  simp [site,v,D]

theorem tiling (w : ℂ) : ∃ x, lattice x ∧ w ∈ cell x := by
  let b := ⌊w.im / D⌋
  let a := ⌊w.re - (b:ℝ)/2⌋
  refine ⟨site a b,⟨a,b,rfl⟩,?_⟩
  rw [cell_iff,site_re,site_im]
  have r : (a:ℝ) ≤ w.re-(b:ℝ)/2 := Int.floor_le _
  have r' : w.re-(b:ℝ)/2 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have t : (b:ℝ) ≤ w.im / D := Int.floor_le _
  have t' : w.im / D < (b:ℝ)+1 := Int.lt_floor_add_one _
  exact ⟨⟨by linarith,by linarith⟩,(le_div_iff₀ D_pos).mp t,
    by linarith [(div_lt_iff₀ D_pos).mp t']⟩

theorem tile_unique {x y w : ℂ} (hx : lattice x) (hy : lattice y)
    (h : w ∈ cell x) (g : w ∈ cell y) : x=y := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  rw [cell_iff,site_re,site_im] at h g
  have r : (b:ℝ) < d+1 := lt_of_mul_lt_mul_right (by linarith [h.2.1,g.2.2] :
      (b:ℝ)*D < (d+1)*D) D_pos.le
  have s : (d:ℝ) < b+1 := lt_of_mul_lt_mul_right (by linarith [g.2.1,h.2.2] :
      (d:ℝ)*D < (b+1)*D) D_pos.le
  have db : d=b := by
    have : b < d+1 := by exact_mod_cast r
    have : d < b+1 := by exact_mod_cast s
    omega
  subst d
  have r1 : (a:ℝ) < c+1 := by linarith [h.1.1,g.1.2]
  have s1 : (c:ℝ) < a+1 := by linarith [g.1.1,h.1.2]
  have ac : a=c := by
    have : a < c+1 := by exact_mod_cast r1
    have : c < a+1 := by exact_mod_cast s1
    omega
  rw [ac]

def tiles (S : Finset ℂ) : Set ℂ := ⋃ x ∈ S, cell x

theorem area (S : Finset ℂ) (H : ∀ x ∈ S, lattice x) :
    volume (tiles S) = ENNReal.ofReal (S.card * D) := by
  have pd : (S : Set ℂ).PairwiseDisjoint cell := by
    intro x hx y hy ne
    exact Set.disjoint_left.mpr fun _ h g => ne (tile_unique (H _ hx) (H _ hy) h g)
  rw [tiles,measure_biUnion_finset pd (fun x _ => cell_measurable x)]
  simp [cell_size, ENNReal.ofReal_mul, nsmul_eq_mul]

theorem areaReal (S : Finset ℂ) (H : ∀ x ∈ S, lattice x) :
    volume.real (tiles S) = S.card * D := by
  rw [Measure.real,area S H,ENNReal.toReal_ofReal (mul_nonneg (by positivity) D_pos.le)]

theorem upper (S : Finset ℂ) (H : ∀ x ∈ S, lattice x)
    {R : ℝ} (pos : 0 ≤ R) (hr : ∀ x ∈ S, ‖x‖ ≤ R) :
    (S.card:ℝ)*D ≤ Real.pi*(R+2)^2 := by
  have sub : tiles S ⊆ ball (0:ℂ) (R+2) := by
    intro w hw
    obtain ⟨x,hx,hw⟩ := Set.mem_iUnion₂.mp hw
    rw [mem_ball, dist_zero_right]
    have b := norm_add_le (w-x) x
    rw [sub_add_cancel] at b
    linarith [cell_close hw,hr x hx]
  have t := measureReal_mono (μ:=volume) sub measure_ball_lt_top.ne
  rw [areaReal S H,Measure.real,Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at t
  simpa [mul_comm,NNReal.pi] using t
end Equi.Grid
