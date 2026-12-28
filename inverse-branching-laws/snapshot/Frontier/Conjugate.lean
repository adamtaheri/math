import Frontier.Model

/-! # The inverse of extinction conditioning at the level of offspring laws

All extinction statements here are limits of finite-generation generating
functions. A law in the inverse image may have a different death probability
for each parent type.
-/
noncomputable section
namespace «GL».Law
open Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Generating function allowing a separate death probability per parent type. -/
def offspringPGF (δ : I → ℝ) (p : I → (J → I) → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  δ i + ∑ w, p i w * monomial x w

/-- The two kinds of event masses after the tilt by `q`. -/
def death (L : Law I J) (q : I → ℝ) (i : I) : ℝ := L.b / q i

def wordMass (L : Law I J) (q : I → ℝ) (i : I) (w : J → I) : ℝ :=
  L.p i w * monomial q w / q i

/-- The tilted law has eventual extinction vector `a`, and conditioning on this
event restores the original masses for every outcome, including death. -/
structure Conjugate (L : Law I J) (δ : I → ℝ) (p : I → (J → I) → ℝ) (a : I → ℝ) :
    Prop where
  death_pos : ∀ i, 0 < δ i
  word_pos : ∀ i w, 0 < p i w
  prob : ∀ i, δ i + ∑ w, p i w = 1
  interior : ∀ i, 0 < a i ∧ a i < 1
  fixed : offspringPGF δ p a = a
  extinction : Tendsto (fun n : ℕ => (offspringPGF δ p)^[n] 0) atTop (𝓝 a)
  condition_death : ∀ i, δ i / a i = L.b
  condition_word : ∀ i w, p i w * monomial a w / a i = L.p i w

theorem death_injective (L : Law I J) : Function.Injective L.death := by
  intro q q' h
  funext i
  have he := congrFun h i
  simp only [death, div_eq_mul_inv] at he
  exact inv_injective (mul_left_cancel₀ L.bpos.ne' he)

/-- All coordinates coincide under iteration starting at zero. -/
def scalar (L : Law I J) (x : ℝ) : ℝ :=
  L.b + (1 - L.b) * x ^ Fintype.card J

theorem pgf_const (L : Law I J) (x : ℝ) :
    L.pgf (fun _ => x) = fun _ => L.scalar x := by
  funext i
  have hp : ∑ w, L.p i w = 1 - L.b := by linarith [L.prob i]
  simp [pgf, monomial, ← sum_mul, hp, scalar]

theorem iterate_pgf_zero (L : Law I J) (n : ℕ) :
    L.pgf^[n] 0 = fun _ => L.scalar^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, L.pgf_const]

theorem b_lt_one [Nonempty I] (L : Law I J) : L.b < 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hp : 0 < ∑ w, L.p i w := sum_pos' (fun _ _ => (L.pos i _).le)
    ⟨fun _ => i, mem_univ _, L.pos i _⟩
  linarith [L.prob i]

theorem scalar_bounds [Nonempty I] (L : Law I J) (n : ℕ) :
    0 ≤ L.scalar^[n] 0 ∧ L.scalar^[n] 0 ≤ 1 ∧
      1 - L.scalar^[n] 0 ≤ ((Fintype.card J : ℝ) * (1 - L.b)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set x := L.scalar^[n] 0
    have hb := (sub_pos.mpr L.b_lt_one).le
    refine ⟨add_nonneg L.bpos.le (mul_nonneg hb (pow_nonneg ih.1 _)), ?_, ?_⟩
    · unfold scalar
      linarith [mul_le_mul_of_nonneg_left
        (pow_le_one₀ (n := Fintype.card J) ih.1 ih.2.1) hb]
    · have hx : 1 - x ^ Fintype.card J ≤ (Fintype.card J : ℝ) * (1 - x) := by
        have ht := one_add_mul_le_pow (show -2 ≤ x - 1 by linarith [ih.1])
          (Fintype.card J)
        rw [show 1 + (x - 1) = x by ring] at ht
        linarith
      calc
        1 - L.scalar x = (1 - L.b) * (1 - x ^ Fintype.card J) := by unfold scalar; ring
        _ ≤ (1 - L.b) * ((Fintype.card J : ℝ) * (1 - x)) := mul_le_mul_of_nonneg_left hx hb
        _ = (Fintype.card J : ℝ) * (1 - L.b) * (1 - x) := by ring
        _ ≤ _ := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left ih.2.2 (mul_nonneg (Nat.cast_nonneg _) hb)

theorem scalar_extinction [Nonempty I] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    Tendsto (fun n : ℕ => L.scalar^[n] 0) atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr L.b_lt_one).le) h
  have ht : Tendsto (fun n : ℕ => 1 - ((Fintype.card J : ℝ) * (1 - L.b)) ^ n)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_comm.mp (L.scalar_bounds n).2.2) (fun n => (L.scalar_bounds n).2.1)

theorem extinction [Nonempty I] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    Tendsto (fun n : ℕ => L.pgf^[n] 0) atTop (𝓝 1) := by
  simp_rw [iterate_pgf_zero]
  exact tendsto_pi_nhds.mpr fun _ => L.scalar_extinction h

/-- The tilted generating function is conjugate by diagonal scaling. -/
theorem offspringPGF_scale (L : Law I J) (q x : I → ℝ) (i : I) :
    offspringPGF (L.death q) (L.wordMass q) x i =
      L.pgf (fun k => q k * x k) i / q i := by
  simp only [offspringPGF, death, wordMass, pgf, monomial, prod_mul_distrib,
    div_eq_mul_inv, add_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem offspringPGF_iterate_zero (L : Law I J) {q : I → ℝ} (hq : ∀ i, 1 < q i) (n : ℕ) :
    (offspringPGF (L.death q) (L.wordMass q))^[n] 0 =
      fun i => (L.pgf^[n] 0) i / q i := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext i
    rw [offspringPGF_scale]
    have hx : (fun k => q k * ((L.pgf^[n] 0) k / q k)) = L.pgf^[n] 0 :=
      funext fun k => mul_div_cancel₀ _ (zero_lt_one.trans (hq k)).ne'
    rw [hx]

theorem conjugate [Nonempty I] (L : Law I J)
    (h : (Fintype.card J : ℝ) * (1 - L.b) < 1)
    {q : I → ℝ} (hq : ∀ i, 1 < q i) (hf : L.pgf q = q) :
    L.Conjugate (L.death q) (L.wordMass q) (fun i => (q i)⁻¹) := by
  have hp (i : I) : 0 < q i := zero_lt_one.trans (hq i)
  have hm (w : J → I) : 0 < monomial q w := prod_pos fun _ _ => hp _
  refine ⟨fun i => div_pos L.bpos (hp i), fun i w =>
      div_pos (mul_pos (L.pos i w) (hm w)) (hp i), ?_,
    fun i => ⟨inv_pos.mpr (hp i), inv_lt_one_of_one_lt₀ (hq i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    have he := congrFun hf i
    unfold pgf at he
    simp only [death, wordMass, div_eq_mul_inv, ← sum_mul, ← add_mul, he,
      mul_inv_cancel₀ (hp i).ne']
  · funext i
    rw [offspringPGF_scale]
    have he : (fun k => q k * (q k)⁻¹) = fun _ => (1:ℝ) :=
      funext fun k => mul_inv_cancel₀ (hp k).ne'
    rw [he, pgf_const]
    simp [scalar]
  · refine tendsto_pi_nhds.mpr fun i => ?_
    simp_rw [L.offspringPGF_iterate_zero hq]
    simpa only [Pi.one_apply, one_div] using
      (tendsto_pi_nhds.mp (L.extinction h) i).div_const (q i)
  · intro i
    simp [death, (hp i).ne']
  · intro i w
    have he : monomial (fun i => (q i)⁻¹) w = (monomial q w)⁻¹ :=
      prod_inv_distrib _
    rw [he, wordMass]
    have h1 := (hp i).ne'
    have h2 := (hm w).ne'
    field_simp

end «GL».Law
