import Comparison

/-! Balancing the areas of planar disks.

The intersection of two disks at fixed separation increases under any
transfer of squared radii that leaves both new values between the old
ones. We prove this by one-dimensional sections. Two such transfers
suffice to equalize a triple of areas exactly. -/

open MeasureTheory Metric Real Set
noncomputable section
namespace Equi.DiskBalance

/-- The sum of the two half-widths increases on making their squares
more nearly equal, keeping their sum of squares fixed. -/
private lemma root_sum {a b c d : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ c) (hd : a ≤ d) (h : a+b=c+d) :
    √a + √b ≤ √c + √d := by
  have hb : 0 ≤ b := by linarith
  have c0 := ha.trans hc
  have d0 := ha.trans hd
  have prod : a*b ≤ c*d := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
      congrArg (a * ·) h]
  have mul : √a * √b ≤ √c * √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt c0,sq_sqrt d0]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,add_sq,sq_sqrt ha,sq_sqrt hb,sq_sqrt c0,sq_sqrt d0]
  linarith only [mul,h]

/-- An interval intersection can be limited by either individual
length or by the sum of the two half-widths minus the separation. -/
private lemma width {a b c d t : ℝ} (ht : 0 ≤ t)
    (hc : a ≤ c) (hd : a ≤ d) (hs : a+b ≤ c+d) :
    min a (t+b) - max (-a) (t-b) ≤ min c (t+d) - max (-c) (t-d) := by
  have x := min_le_left a (t+b)
  have y := le_max_left (-a) (t-b)
  have z := le_max_right (-a) (t-b)
  rw [le_sub_iff_add_le,le_min_iff,←le_sub_iff_add_le',←le_sub_iff_add_le',
    max_le_iff,max_le_iff]
  constructor <;> constructor <;> linarith only [x,y,z,hc,hd,ht,hs]

private def sectionAt (a b t : ℝ) := {y : ℝ | y^2 ≤ a ∧ (y-t)^2 ≤ b}

private lemma section_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    sectionAt a b t = Icc (max (-√a) (t - √b)) (min √a (t + √b)) := by
  ext y
  have abs_sq (z w : ℝ) (hw : 0 ≤ w) : z^2 ≤ w ↔ -√w ≤ z ∧ z ≤ √w := by
    rw [← abs_le, Real.le_sqrt (abs_nonneg _) hw, sq_abs]
  simp only [sectionAt,mem_setOf_eq,abs_sq y a ha,abs_sq (y-t) b hb,
    mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨u,v⟩,p,q⟩
    exact ⟨⟨u,by linarith⟩,v,by linarith⟩
  · rintro ⟨⟨u,v⟩,p,q⟩
    exact ⟨⟨u,p⟩,by linarith,by linarith⟩

private lemma section_le {a b c d t : ℝ} (ht : 0 ≤ t)
    (hc : a ≤ c) (hd : a ≤ d) (h : a+b=c+d) :
    volume (sectionAt a b t) ≤ volume (sectionAt c d t) := by
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by linarith
    rw [section_eq ha hb,section_eq (ha.trans hc) (ha.trans hd),
      Real.volume_Icc,Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (width ht (sqrt_le_sqrt hc)
      (sqrt_le_sqrt hd) (root_sum ha hc hd h))
  · have empty : sectionAt a b t = ∅ := by
      exact eq_empty_of_forall_notMem fun y hy => ha ((sq_nonneg y).trans hy.1)
    rw [empty,measure_empty]
    exact zero_le _

/-- Squared radii a,b, displacement t. -/
def lens (t : ℂ) (a b : ℝ) := {z : ℂ | ‖z‖^2 ≤ a ∧ ‖z-t‖^2 ≤ b}

private lemma meas_lens (t : ℂ) (a b : ℝ) : MeasurableSet (lens t a b) :=
  (measurableSet_le (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2)) measurable_const).inter
    (measurableSet_le (by fun_prop : Measurable (fun z : ℂ => ‖z-t‖^2)) measurable_const)

private lemma slice_vertical (a b t x : ℝ) :
    Prod.mk x ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' lens ⟨0,t⟩ a b) =
      sectionAt (a-x^2) (b-x^2) t := by
  ext y
  simp only [mem_preimage,lens,mem_setOf_eq,Complex.measurableEquivRealProd_symm_apply,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sub_zero,sectionAt]
  simp only [pow_two,le_sub_iff_add_le']

private lemma vertical_volume (a b t : ℝ) :
    volume (lens ⟨0,t⟩ a b) =
      ∫⁻ x : ℝ, volume (sectionAt (a-x^2) (b-x^2) t) := by
  have meas := (meas_lens ⟨0,t⟩ a b).preimage Complex.measurableEquivRealProd.symm.measurable
  rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
    (meas_lens ⟨0,t⟩ a b).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply meas]
  simp_rw [slice_vertical]

private lemma mulDet (z : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ z) = ‖z‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two,Complex.sq_norm,
    Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI]

private lemma rotate (a b : ℝ) (t u : ℂ) (hu : ‖u‖ = 1) :
    volume (lens (u*t) a b) = volume (lens t a b) := by
  have nz : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have test (z : ℂ) : u*z ∈ lens (u*t) a b ↔ z ∈ lens t a b := by
    simp only [lens,mem_setOf_eq,←mul_sub,norm_mul,hu,one_mul]
  have image : (LinearMap.mulLeft ℝ u) '' (lens t a b) = lens (u*t) a b := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (test x).mpr hx
    · intro hz
      have e : u*(z/u) = z := mul_div_cancel₀ _ nz
      exact ⟨z/u,(test _).mp (by rw [e]; exact hz),e⟩
  rw [←image,Measure.addHaar_image_linearMap,mulDet,hu]
  simp

private lemma vertical (t : ℂ) (a b : ℝ) :
    volume (lens t a b) = volume (lens ⟨0,‖t‖⟩ a b) := by
  let z : ℂ := ⟨0,‖t‖⟩
  have zz : ‖z‖ = ‖t‖ := by
    have h : ‖z‖^2 = ‖t‖^2 := by
      rw [Complex.sq_norm z,Complex.normSq_apply]
      simp [z,pow_two]
    exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
      (le_of_sq_le_sq h.ge (norm_nonneg _))
  by_cases h : t=0
  · subst t
    simp only [norm_zero]
    rfl
  have nz : z ≠ 0 := norm_pos_iff.mp (by rw [zz]; exact norm_pos_iff.mpr h)
  have hu : ‖t/z‖ = 1 := by rw [norm_div,zz,div_self (norm_ne_zero_iff.mpr h)]
  have eq := rotate a b z (t/z) hu
  rw [div_mul_cancel₀ _ nz] at eq
  exact eq

/-- Transferring squared radius from the larger disk to the smaller disk
increases the intersection, as long as both new sizes lie within the old range. -/
theorem balance (t : ℂ) {a b c d : ℝ} (hc : a ≤ c) (hd : a ≤ d) (h : a+b=c+d) :
    volume (lens t a b) ≤ volume (lens t c d) := by
  rw [vertical t a b,vertical t c d,vertical_volume,vertical_volume]
  apply lintegral_mono
  intro x
  exact section_le (norm_nonneg t) (sub_le_sub hc (le_refl _))
    (sub_le_sub hd (le_refl _)) (by linarith only [h])

private lemma lens_eq (t : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    lens t (r^2) (s^2) = closedBall (0:ℂ) r ∩ closedBall t s := by
  ext z
  simp only [lens,mem_setOf_eq,mem_inter_iff,mem_closedBall,
    dist_eq_norm,sub_zero,sq_le_sq₀ (norm_nonneg z) hr,sq_le_sq₀ (norm_nonneg (z-t)) hs]

/-- The area of two overlapping disks of fixed total area is largest
at equal areas, with no restriction on the distance between centers. -/
theorem overlap_le_equal (t : ℂ) {r s R : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : 0 ≤ R) (eq : r^2+s^2=2*R^2) :
    volume (closedBall (0:ℂ) r ∩ closedBall t s) ≤
      volume (closedBall (0:ℂ) R ∩ closedBall t R) := by
  rw [←lens_eq t hr hs,←lens_eq t hR hR]
  rcases le_total (r^2) (s^2) with h|h
  · exact balance t (by linarith) (by linarith) (by linarith)
  · have swap (a b : ℝ) : volume (lens t a b) = volume (lens t b a) := by
      have pre : (fun z : ℂ => t-z) ⁻¹' lens t b a = lens t a b := by
        ext z
        simp only [mem_preimage,lens,mem_setOf_eq,show t-z-t = -z by ring,norm_neg,
          norm_sub_rev t z,and_comm]
      rw [←pre]
      exact (Measure.measurePreserving_sub_left (volume : Measure ℂ) t).measure_preimage
        (meas_lens t b a).nullMeasurableSet
    rw [swap (r^2) (s^2)]
    exact balance t (by linarith) (by linarith) (by linarith)

/-- The three squared radii enter through the two free coordinates
and the norm of their sum. -/
def domain (a b c : ℝ) :=
  {p : ℂ × ℂ | ‖p.1‖^2 ≤ a ∧ ‖p.2‖^2 ≤ b ∧ ‖p.1+p.2‖^2 ≤ c}

theorem measurable_domain (a b c : ℝ) : MeasurableSet (domain a b c) := by
  unfold domain
  have h₁ : Measurable (fun p : ℂ × ℂ => ‖p.1‖^2) := by fun_prop
  have h₂ : Measurable (fun p : ℂ × ℂ => ‖p.2‖^2) := by fun_prop
  have h₃ : Measurable (fun p : ℂ × ℂ => ‖p.1+p.2‖^2) := by fun_prop
  exact (measurableSet_le h₁ measurable_const).inter
    ((measurableSet_le h₂ measurable_const).inter (measurableSet_le h₃ measurable_const))

private lemma swap_first (a b c : ℝ) :
    volume (domain a b c) = volume (domain b a c) := by
  have sw : MeasurePreserving (Prod.swap : ℂ × ℂ → ℂ × ℂ) volume volume :=
    Measure.measurePreserving_swap
  have pre : Prod.swap ⁻¹' domain b a c = domain a b c := by
    ext p
    simp only [domain,mem_preimage,mem_setOf_eq,Prod.fst_swap,Prod.snd_swap,add_comm p.2]
    tauto
  rw [←pre]
  exact sw.measure_preimage (measurable_domain b a c).nullMeasurableSet

private lemma swap_last (a b c : ℝ) :
    volume (domain a b c) = volume (domain a c b) := by
  let F := fun p : ℂ × ℂ => (p.1,-(p.1+p.2))
  have sw : MeasurePreserving F volume volume :=
    ((MeasurePreserving.id (volume : Measure ℂ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℂ))).comp
        (measurePreserving_prod_add volume volume)
  have pre : F ⁻¹' domain a c b = domain a b c := by
    ext p
    simp only [domain,mem_preimage,mem_setOf_eq,F,norm_neg,
      show p.1 + -(p.1+p.2) = -p.2 by ring]
    tauto
  rw [←pre]
  exact sw.measure_preimage (measurable_domain a c b).nullMeasurableSet

private lemma fiber (k a b : ℝ) (x : ℂ) :
    Prod.mk x ⁻¹' domain k a b = if ‖x‖^2 ≤ k then lens (-x) a b else ∅ := by
  ext y
  split <;> rename_i hx <;> simp [domain,lens,hx,add_comm y x]

private lemma transfer (k : ℝ) {a b c d : ℝ} (hc : a ≤ c) (hd : a ≤ d) (h : a+b=c+d) :
    volume (domain k a b) ≤ volume (domain k c d) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_domain k a b),
    Measure.prod_apply (measurable_domain k c d)]
  apply lintegral_mono
  intro x
  simp only [fiber]
  split
  · exact balance (-x) hc hd h
  · exact le_rfl

private lemma equalize (k : ℝ) {a b m : ℝ} (h : a+b=2*m) :
    volume (domain k a b) ≤ volume (domain k m m) := by
  rcases le_total a b with ab|ab
  · exact transfer k (by linarith) (by linarith) (by linarith)
  · rw [swap_last k a b]
    exact transfer k (by linarith) (by linarith) (by linarith)

private lemma two_steps {a b c m : ℝ} (h : a+b+c=3*m) (lo : a ≤ m) (hi : m ≤ c) :
    volume (domain a b c) ≤ volume (domain m m m) := by
  calc
    _ = volume (domain b a c) := swap_first a b c
    _ ≤ volume (domain b m (a+c-m)) := transfer b lo (by linarith) (by ring)
    _ = volume (domain m b (a+c-m)) := swap_first b m _
    _ ≤ _ := equalize m (by linarith)

private lemma first_small {a b c m : ℝ} (h : a+b+c=3*m) (lo : a ≤ m) :
    volume (domain a b c) ≤ volume (domain m m m) := by
  by_cases hi : m ≤ c
  · exact two_steps h lo hi
  · rw [swap_last a b c]
    exact two_steps (by linarith) lo (by linarith)

/-- Equalizing all three squared radii increases the four-dimensional volume.
One transfer sets one of the three values to the mean.
A second transfer averages the other two. -/
theorem three {a b c m : ℝ} (h : a+b+c=3*m) :
    volume (domain a b c) ≤ volume (domain m m m) := by
  by_cases ha : a ≤ m
  · exact first_small h ha
  by_cases hb : b ≤ m
  · rw [swap_first]
    exact first_small (by linarith) hb
  rw [swap_last,swap_first]
  exact first_small (by linarith) (by linarith)

private lemma equal_form {m : ℝ} (hm : 0 ≤ m) :
    volume.real (domain m m m) = beta * (π*m)^2 := by
  rcases hm.eq_or_lt with hz|hp
  · subst m
    have zero : domain 0 0 0 = {(0,0)} := by
      ext ⟨x,y⟩
      simp only [domain,mem_setOf_eq,mem_singleton_iff,Prod.mk.injEq]
      constructor
      · rintro ⟨a,b,_⟩
        exact ⟨norm_eq_zero.mp (by nlinarith [norm_nonneg x]),
          norm_eq_zero.mp (by nlinarith [norm_nonneg y])⟩
      · rintro ⟨rfl,rfl⟩
        simp
    rw [Measure.real,zero,←Set.singleton_prod_singleton,Measure.volume_eq_prod,Measure.prod_prod]
    simp
  · have eq : domain m m m = closedTriples (√m) := by
      ext p
      simp only [domain,closedTriples,mem_setOf_eq,mem_closedBall,dist_zero_right,
        norm_neg,Real.le_sqrt (norm_nonneg _) hm]
    rw [eq,closedVolume (Real.sqrt_pos_of_pos hp),sq_sqrt hm]

theorem volume_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume.real (domain a b c) ≤ beta * (π*((a+b+c)/3))^2 := by
  let m := (a+b+c)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have finite : volume (domain m m m) ≠ ⊤ := by
    have sub : domain m m m ⊆ closedBall (0:ℂ) (√m) ×ˢ closedBall (0:ℂ) (√m) := by
      intro p h
      simp only [Set.mem_prod,mem_closedBall,dist_zero_right,
        Real.le_sqrt (norm_nonneg _) hm]
      exact ⟨h.1,h.2.1⟩
    apply measure_ne_top_of_subset sub
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  rw [← equal_form hm]
  exact ENNReal.toReal_mono finite (three (by unfold m; ring))

end Equi.DiskBalance

end
