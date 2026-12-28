import SteinerBase
import Average
open MeasureTheory Metric Set
noncomputable section
namespace Steiner

theorem frame_norm_sq {u : ℂ} (hu : ‖u‖ = 1) (x y : ℝ) :
    ‖frame u (x,y)‖^2 = x^2+y^2 := by
  rw [frame,norm_mul,hu,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem disk_slice {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    slice u (ball 0 r) x = center (2 * Real.sqrt (r^2 - x^2)) := by
  ext y
  simp only [slice,mem_setOf,mem_ball,dist_zero_right,center,mem_Ioo,
    show ∀ t : ℝ, 2*t/2 = t by intro t; ring,← abs_lt]
  rw [Real.lt_sqrt (abs_nonneg _) ,sq_abs,lt_sub_iff_add_lt',← frame_norm_sq hu]
  exact (sq_lt_sq₀ (norm_nonneg _) hr).symm

private lemma center_len (a : ℝ) :
    volume (center a) = ENNReal.ofReal a := by
  rw [center,Real.volume_Ioo]
  congr 1
  ring

private lemma center_order {a b : ℝ} (ab : a ≤ b) : center a ⊆ center b := by
  intro y hy
  rcases hy with ⟨p,q⟩
  exact ⟨by linarith,by linarith⟩

theorem stable_region {u : ℂ} (hu : ‖u‖ = 1) {S : ℝ} (hs : 0 ≤ S)
    {A : Set ℂ} (ba : A ⊆ ball 0 S) : symm u A ⊆ ball 0 S := by
  intro z hz
  let x := (z/u).re
  let y := (z/u).im
  have recov : frame u (x,y) = z := by
    unfold frame x y
    rw [Complex.re_add_im,mul_div_cancel₀ _ (norm_pos_iff.mp (by rw [hu]; norm_num))]
  suffices y ∈ slice u (ball 0 S) x by
    change frame u (x,y) ∈ ball 0 S at this
    rwa [recov] at this
  have sb : slice u A x ⊆ slice u (ball 0 S) x := fun _ h => ba h
  rw [disk_slice hu hs] at sb ⊢
  have h := measure_mono (μ:=volume) sb
  rw [center_len] at h
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at le
  exact center_order le hz

theorem accessible (t : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ s : ℝ, t = u*((s:ℂ)*Complex.I) := by
  by_cases h : t = 0
  · exact ⟨1,norm_one,0,by simp [h]⟩
  have p := norm_pos_iff.mpr h
  let g := (↑‖t‖ : ℂ)*Complex.I
  have ng : ‖g‖ = ‖t‖ := by simp [g]
  have hn : g ≠ 0 := norm_pos_iff.mp (by rw [ng]; exact p)
  refine ⟨t/g,by rw [norm_div,ng,div_self p.ne'],‖t‖,(div_mul_cancel₀ _ hn).symm⟩

lemma moved_meas {A D : Set ℂ} (a : MeasurableSet A) (d : MeasurableSet D) (t : ℂ) :
    MeasurableSet (moved A D t) := by
  have tr : Measurable (fun z : ℂ => z+t) := by fun_prop
  exact a.inter (d.compl.inter ((d.preimage tr).inter (a.compl.preimage tr)))

theorem lengths_fixed {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} {S : ℝ}
    (ba : A ⊆ ball 0 S) (x : ℝ) : volume (slice u (symm u A) x) = volume (slice u A x) := by
  have f := measure_ne_top_of_subset (slice_subset hu (ba.trans ball_subset_closedBall) x)
    (measure_closedBall_lt_top (μ:=volume)).ne
  rw [slice_symm hu,center_len,measureReal_def,ENNReal.ofReal_toReal f]

theorem total_fixed {u : ℂ} (hu : ‖u‖ = 1) {A : Set ℂ} {S : ℝ}
    (ma : MeasurableSet A) (ba : A ⊆ ball 0 S) : volume (symm u A) = volume A := by
  rw [area_slices hu (measurable_symm _ ma), area_slices hu ma]
  exact lintegral_congr (lengths_fixed hu ba)

private theorem slice_gain {A : Set ℂ} {S r : ℝ} (ma : MeasurableSet A)
    (ba : A ⊆ ball 0 S) (hr : 0 ≤ r) {u : ℂ} (hu : ‖u‖ = 1) (s x : ℝ) :
    volume (slice u (A ∩ ball 0 r) x) +
      volume (slice u (moved A (ball 0 r) (u*((s:ℂ)*Complex.I))) x) ≤
    volume (slice u (symm u A ∩ ball 0 r) x) := by
  let D : Set ℂ := ball 0 r
  let t := u*((s:ℂ)*Complex.I)
  let E := slice u (A ∩ D) x
  let Z := slice u (moved A D t) x
  have mz : MeasurableSet Z := measurable_slice u (moved_meas ma measurableSet_ball t) x
  have a : volume E + volume Z ≤ volume (slice u (symm u A) x) := by
    have sep : Disjoint E Z := disjoint_left.mpr fun _ h k => k.2.1 h.2
    rw [← measure_union sep mz,lengths_fixed hu ba]
    exact measure_mono (fun _ h => h.elim (fun e => e.1) (fun z => z.1))
  have d : volume E + volume Z ≤ volume (slice u D x) := by
    let W := (fun y : ℝ => y + -s) ⁻¹' Z
    have mw : MeasurableSet W := mz.preimage (by fun_prop)
    have inner : ∀ y ∈ W, frame u (x,y) ∈ D ∧ frame u (x,y) ∉ A := by
      intro y hy
      have v : frame u (x,y + -s) + t ∈ D ∧ frame u (x,y + -s) + t ∉ A := hy.2.2
      have eq : frame u (x,y + -s) + t = frame u (x,y) := by
        simp only [frame,t,Complex.ofReal_add,Complex.ofReal_neg]
        ring
      rwa [eq] at v
    have sep : Disjoint E W := disjoint_left.mpr fun y h k => (inner y k).2 h.1
    rw [← measure_preimage_add_right volume (-s) Z,← measure_union sep mw]
    exact measure_mono (fun y h => h.elim (fun e => e.2) (fun w => (inner y w).1))
  have nested : slice u (symm u A) x ⊆ slice u D x ∨ slice u D x ⊆ slice u (symm u A) x := by
    rw [slice_symm hu, disk_slice hu hr]
    exact (le_total _ _).imp center_order center_order
  change volume E + volume Z ≤ volume (slice u (symm u A) x ∩ slice u D x)
  rcases nested with sub | sub
  · rwa [inter_eq_left.mpr sub]
  · rwa [inter_eq_right.mpr sub]

theorem area_gain {A : Set ℂ} {S r : ℝ} (ma : MeasurableSet A)
    (ba : A ⊆ ball 0 S) (hr : 0 ≤ r) {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) :
    volume (A ∩ ball 0 r) + volume (moved A (ball 0 r) (u*((s:ℂ)*Complex.I))) ≤
    volume (symm u A ∩ ball 0 r) := by
  have m := ma.inter (measurableSet_ball (x:=(0:ℂ)) (ε:=r))
  have p : Measurable (fun x => volume (slice u (A ∩ ball 0 r) x)) :=
    measurable_measure_prodMk_left (m.preimage (measurable_frame u))
  rw [area_slices hu m,area_slices hu (moved_meas ma measurableSet_ball _),
    area_slices hu ((measurable_symm _ ma).inter measurableSet_ball),← lintegral_add_left p]
  exact lintegral_mono (slice_gain ma ba hr hu s)

private lemma area_parts {A D : Set ℂ} {S : ℝ} (ma : MeasurableSet A)
    (md : MeasurableSet D) (ba : A ⊆ ball 0 S) :
    volume.real (A ∩ D) + volume.real (A \ D) = volume.real A := by
  have sep : Disjoint (A ∩ D) (A \ D) := disjoint_left.mpr fun _ h k => k.2 h.2
  have eq : (A ∩ D) ∪ (A \ D) = A := by ext; simp
  rw [← measureReal_union sep (ma.diff md)
    (measure_ne_top_of_subset (inter_subset_left.trans ba) measure_ball_lt_top.ne)
    (measure_ne_top_of_subset (show A \ D ⊆ ball 0 S from fun _ h => ba h.1) measure_ball_lt_top.ne),eq]

def defect (A : Set ℂ) (r : ℝ) : ℝ := volume.real (A \ ball 0 r)

lemma defect_nonneg (A : Set ℂ) (r : ℝ) : 0 ≤ defect A r := ENNReal.toReal_nonneg

theorem defect_gain {A : Set ℂ} {S r : ℝ} (hs : 0 < S) (ma : MeasurableSet A)
    (ba : A ⊆ ball 0 S) (hr : 0 ≤ r) {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) :
    defect (symm u A) r + volume.real (moved A (ball 0 r) (u*((s:ℂ)*Complex.I))) ≤
    defect A r := by
  have eq : volume.real (symm u A) = volume.real A := by
    rw [measureReal_def,measureReal_def,total_fixed hu ma ba]
  have f : volume (symm u A ∩ ball 0 r) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have g := ENNReal.toReal_mono f (area_gain ma ba hr hu s)
  rw [ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
    (measure_ne_top_of_subset (show moved A (ball 0 r) (u*((s:ℂ)*Complex.I)) ⊆ ball 0 S
      from fun _ h => ba h.1) measure_ball_lt_top.ne)] at g
  have old := area_parts ma (measurableSet_ball (x:=(0:ℂ)) (ε:=r)) ba
  have new := area_parts (measurable_symm u ma) (measurableSet_ball (x:=(0:ℂ)) (ε:=r))
    (stable_region hu hs.le ba)
  unfold defect
  simp only [measureReal_def] at eq old new ⊢
  linarith only [eq,old,new,g]
end Steiner
