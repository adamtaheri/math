import RealBound.ShellEq

/-! # Realizing the guard and interval equations with strictly positive coefficients -/
noncomputable section
namespace «GL».Excess
open Finset Filter Topology
open scoped Classical
namespace Tensor
variable {I : Type} [Fintype I]
def lin (f : (I → ℝ) → ℝ) := ∃ c : I → ℝ, ∀ x, f x = ∑ i, c i * x i
def quad (f : (I → ℝ) → ℝ) :=
  ∃ c : I → I → ℝ, ∀ x, f x = ∑ i, ∑ j, c i j * x i * x j

theorem coord [DecidableEq I] (i : I) : lin (fun x => x i) :=
  ⟨fun j => if j = i then 1 else 0, fun x => by simp⟩

theorem diff {f g : (I → ℝ) → ℝ} (hf : lin f) (hg : lin g) :
    lin (fun x => f x - g x) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,h'⟩ := hg
  exact ⟨fun i => a i - b i, fun x => by simp only [sub_mul,sum_sub_distrib,h,h']⟩

theorem add {f g : (I → ℝ) → ℝ} (hf : lin f) (hg : lin g) :
    lin (fun x => f x + g x) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,h'⟩ := hg
  exact ⟨fun i => a i + b i, fun x => by simp only [add_mul,sum_add_distrib,h,h']⟩

theorem scale (r : ℝ) {f : (I → ℝ) → ℝ} (hf : lin f) :
    lin (fun x => r*f x) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨fun i => r*a i,fun x => by simp only [h,mul_sum,mul_assoc]⟩

theorem prod {f g : (I → ℝ) → ℝ} (hf : lin f) (hg : lin g) :
    quad (fun x => f x * g x) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,h'⟩ := hg
  refine ⟨fun i j => a i * b j,fun x => ?_⟩
  dsimp only
  rw [h,h',sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem neg {f : (I → ℝ) → ℝ} (hf : quad f) : quad (fun x => -f x) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨fun i j => -a i j, fun x => by simp only [neg_mul,sum_neg_distrib,h]⟩

variable {k n : ℕ}
private theorem mass_lin : lin (@mass k n) := ⟨weight,fun _ => rfl⟩

private theorem extra (p : DataIx k n) :
    quad (fun x : Vec k n => -test p.2 (gap x p.1) (mass x)) := by
  have hv : lin (fun x : Vec k n => gap x p.1) :=
    diff (add (coord (I:=Types k n) (.inl (some p.1,true))) (coord (I:=Types k n) (.inl (some p.1,false))))
      (add (coord (I:=Types k n) (.inl (none,true))) (coord (I:=Types k n) (.inl (none,false))))
  apply neg
  unfold test
  by_cases hi : p.2.val = 0
  · simp only [if_pos hi,div_eq_inv_mul]
    exact prod hv (diff (scale _ mass_lin) hv)
  simp only [if_neg hi, mul_div_right_comm]
  exact prod (diff hv (scale _ mass_lin)) (diff hv (scale _ mass_lin))

private theorem parts (i : Types k n) :
    ∃ (p : Types k n → Types k n → ℝ) (r : Types k n → ℝ),
      ∀ (x : Vec k n) (δ : ℝ), correction δ x i = mass x ^ 2 +
      δ*(∑ j, ∑ l, p j l * x j * x l) + x i*(∑ j, r j * x j) := by
  rcases i with ⟨j,b⟩|p
  · obtain ⟨r,h⟩ := scale (-2) (coord (I:=Types k n) (.inl (j,!b)))
    refine ⟨fun _ _ => 0, r, fun x δ => ?_⟩
    rw [← h,correction]
    cases b <;> simp [left,right] <;> ring
  obtain ⟨q,hq⟩ := extra p
  obtain ⟨r,h⟩ := diff (coord (I:=Types k n) (.inr p)) (scale 2 mass_lin)
  refine ⟨q,r,fun x δ => ?_⟩
  rw [← hq,← h,correction,entry]
  ring

private theorem choose_params [NeZero k] [NeZero n]
    (p : Types k n → Types k n → Types k n → ℝ)
    (r : Types k n → Types k n → ℝ) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ i j l, 0 < weight j * weight l + δ*p i j l) ∧
      (∀ i j, 0 < r i j + K*weight j) := by
  have ht : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ i j l, 0 < weight j * weight l + δ*p i j l := by
    simp only [eventually_all]
    intro i j l
    have hc : ContinuousAt (fun δ : ℝ => weight j * weight l + δ*p i j l) 0 := by fun_prop
    exact continuousAt_const.eventually_lt hc (by simpa using mul_pos (weight_pos j) (weight_pos l))
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x hx h
    exact ⟨hx,le_of_lt h⟩
  have hk : ∀ᶠ K : ℝ in atTop, ∀ i j, 0 < r i j + K*weight j := by
    simp only [eventually_all]
    intro i j
    filter_upwards [eventually_gt_atTop (-r i j/weight j)] with K h
    linarith [(div_lt_iff₀ (weight_pos j)).mp h]
  obtain ⟨δ,⟨hd,hu⟩,hp⟩ := (hs.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨K,hK⟩ := hk.exists
  exact ⟨δ,K,hd,hu,hp,hK⟩

/-- The eigenvector correction is absorbed by the eigenvalue, while
the ordered tensor itself is strictly positive in every entry. -/
theorem realize (k n : ℕ) [NeZero k] [NeZero n] :
    ∃ (δ K : ℝ) (C : Types k n → Types k n → Types k n → ℝ),
      0 < δ ∧ δ ≤ 1/4 ∧ (∀ i j l, 0 < C i j l) ∧
      ∀ x : Vec k n, ∀ i, (∑ j, ∑ l, C i j l * x j * x l) =
        correction δ x i + K * mass x * x i := by
  choose p r hp using (parts (k:=k) (n:=n))
  obtain ⟨δ,K,hd,hu,hq,hr⟩ := choose_params p r
  let C (i j l : Types k n) :=
    weight j * weight l + δ*p i j l + if j = i then r i l + K*weight l else 0
  refine ⟨δ,K,C,hd,hu,fun i j l => add_pos_of_pos_of_nonneg (hq i j l)
    (by split; exact (hr i l).le; exact le_rfl),fun x i => ?_⟩
  have h₁ : (∑ j, ∑ l, weight j * weight l * x j * x l) = mass x ^ 2 := by
    rw [mass,sq,sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have h₂ : (∑ j, ∑ l, δ * p i j l * x j * x l) =
      δ * ∑ j, ∑ l, p i j l * x j * x l := by
    simp only [mul_sum,mul_assoc]
  have h₃ : (∑ j, ∑ l, (if j = i then r i l + K * weight l else 0) * x j * x l) =
      x i * (∑ j, r i j * x j) + K * mass x * x i := by
    rw [sum_eq_single i]
    · rw [mass,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [if_pos rfl]; ring
    · intro j _ hj; simp [hj]
    · simp
  rw [hp]
  have he (j l : Types k n) : C i j l * x j * x l =
      weight j * weight l * x j * x l + δ*p i j l * x j * x l +
      (if j = i then r i l + K*weight l else 0)*x j*x l := by unfold C; ring
  simp_rw [he, sum_add_distrib]
  rw [h₁,h₂,h₃,add_assoc]
  ring
end Tensor
end «GL».Excess
