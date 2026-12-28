import RealBound

/-!
# Positive selection and arbitrary transmission

A direct transcription of Altenberg (2010), Theorem 3, equation (11),
in its strictly positive subfamily. No branching-process bridge is required.
-/

noncomputable section
namespace Transmission
open Finset «GL».Excess

variable {I : Type} [Fintype I]

abbrev Tensor (I : Type) := I → I → I → ℝ

/-- Strictly positive fitness and stochastic transmission, invariant under
exchange of the two parents. -/
structure Model (I : Type) [Fintype I] where
  W : I → I → ℝ
  T : Tensor I
  fitness_pos : ∀ j k, 0 < W j k
  transmission_pos : ∀ i j k, 0 < T i j k
  fitness_symmetric : ∀ j k, W j k = W k j
  transmission_symmetric : ∀ i j k, T i j k = T i k j
  stochastic : ∀ j k, ∑ i, T i j k = 1

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def Model.mean (P : Model I) (x : I → ℝ) := ∑ j, ∑ k, P.W j k * x j * x k

/-- Equation (11), with the sum over ordered parent pairs. -/
def Model.g (P : Model I) (x : I → ℝ) (i : I) :=
  (∑ j, ∑ k, P.T i j k * P.W j k * x j * x k) / P.mean x

def Model.fixed (P : Model I) : Set (I → ℝ) :=
  {x | x ∈ simplex I ∧ P.g x = x}

/-- Every member of the set is isolated in the ambient real topology. -/
def isolated (S : Set (I → ℝ)) :=
  ∀ x ∈ S, ∃ U : Set (I → ℝ), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ S → y = x

theorem finite_isolated {S : Set (I → ℝ)} (hf : S.Finite) : isolated S := by
  intro x hx
  have h : (S \ {x}).Finite := hf.subset Set.diff_subset
  exact ⟨(S \ {x})ᶜ, h.isClosed.isOpen_compl, by simp, fun y hy hys => by
    by_contra hne
    exact hy ⟨hys, hne⟩⟩

private theorem strict_quadratic (A : I → I → ℝ) (hp : ∀ j k, 0 < A j k)
    {x : I → ℝ} (hx : x ∈ simplex I) : 0 < ∑ j, ∑ k, A j k * x j * x k := by
  have he : ∃ j, 0 < x j := by
    by_contra! h
    have H := sum_nonpos (s := univ) (fun j _ => h j)
    rw [hx.2] at H
    exact (not_le_of_gt zero_lt_one) H
  obtain ⟨a, ha⟩ := he
  have h (j k) := mul_nonneg (mul_nonneg (hp j k).le (hx.1 j)) (hx.1 k)
  exact sum_pos' (fun j _ => sum_nonneg fun k _ => h j k)
    ⟨a, mem_univ _, sum_pos' (fun k _ => h a k)
      ⟨a, mem_univ _, mul_pos (mul_pos (hp a a) ha) ha⟩⟩

theorem Model.mean_positive (P : Model I) {x : I → ℝ} (hx : x ∈ simplex I) :
    0 < P.mean x := strict_quadratic P.W P.fitness_pos hx

theorem Model.maps_inside (P : Model I) {x : I → ℝ} (hx : x ∈ simplex I) (i : I) :
    0 < P.g x i := by
  exact div_pos (strict_quadratic (fun j k => P.T i j k * P.W j k)
    (fun j k => mul_pos (P.transmission_pos i j k) (P.fitness_pos j k)) hx)
    (P.mean_positive hx)

theorem Model.numerator_sum (P : Model I) (x : I → ℝ) :
    (∑ i, ∑ j, ∑ k, P.T i j k * P.W j k * x j * x k) = P.mean x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul, ← sum_mul, ← sum_mul, P.stochastic, one_mul]

theorem Model.maps_simplex (P : Model I) {x : I → ℝ} (hx : x ∈ simplex I) :
    P.g x ∈ simplex I := by
  refine ⟨fun i => (P.maps_inside hx i).le, ?_⟩
  simp only [Model.g, ← sum_div, P.numerator_sum, div_self (P.mean_positive hx).ne']

theorem Model.fixed_interior (P : Model I) {x : I → ℝ} (hx : x ∈ P.fixed) (i : I) :
    0 < x i := by
  have h := P.maps_inside hx.1 i
  rwa [hx.2] at h

/-- On the simplex, positive rays and fixed points coincide exactly. -/
theorem Model.fixed_iff (P : Model I) (x : I → ℝ) :
    x ∈ P.fixed ↔ ray (fun i j k => P.T i j k * P.W j k) (fun _ => 1) x := by
  constructor
  · intro hx
    refine ⟨P.fixed_interior hx, by simpa only [one_mul] using hx.1.2, P.mean x, ?_⟩
    intro i
    rw [mul_comm]
    exact (div_eq_iff (P.mean_positive hx.1).ne').mp (congrFun hx.2 i)
  · rintro ⟨hp,h1,r,hr⟩
    simp only [one_mul] at h1
    have hx : x ∈ simplex I := ⟨fun i => (hp i).le, h1⟩
    have hm : P.mean x = r := by
      rw [← P.numerator_sum]
      simp_rw [hr]
      rw [← mul_sum,h1,mul_one]
    refine ⟨hx,funext fun i => (div_eq_iff (P.mean_positive hx).ne').mpr ?_⟩
    rw [hm,mul_comm]
    exact hr i

def symmetrize (A : Tensor I) : Tensor I :=
  fun i j k => (A i j k + A i k j) / 2

private theorem same_form (A : Tensor I) (x : I → ℝ) (i : I) :
    (∑ j, ∑ k, symmetrize A i j k * x j * x k) =
      ∑ j, ∑ k, A i j k * x j * x k := by
  have flip : (∑ j, ∑ k, A i k j * x j * x k) = ∑ j, ∑ k, A i j k * x j * x k := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have split (j k) : symmetrize A i j k * x j * x k =
      (A i j k * x j * x k + A i k j * x j * x k) / 2 := by
    unfold symmetrize
    ring
  simp_rw [split, ← sum_div, sum_add_distrib]
  rw [flip]
  ring

/-- Factor the symmetrized ordered tensor into fitness and transmission. -/
private theorem factor [Nonempty I] (A : Tensor I) (hp : ∀ i j k, 0 < A i j k) :
    ∃ P : Model I, ∀ i j k, P.T i j k * P.W j k = symmetrize A i j k := by
  let B := symmetrize A
  let W (j k) := ∑ i, B i j k
  have hb (i j k) : 0 < B i j k := div_pos (add_pos (hp i j k) (hp i k j)) (by norm_num)
  have hw (j k) : 0 < W j k := sum_pos (fun i _ => hb i j k) univ_nonempty
  have hs (i j k) : B i j k = B i k j := by simp only [B,symmetrize,add_comm]
  have ht (j k) : W j k = W k j := sum_congr rfl fun i _ => hs i j k
  let P : Model I := {
    W := W
    T := fun i j k => B i j k / W j k
    fitness_pos := hw
    transmission_pos := fun i j k => div_pos (hb i j k) (hw j k)
    fitness_symmetric := ht
    transmission_symmetric := fun i j k => by rw [hs i j k,ht j k]
    stochastic := fun j k => by rw [← sum_div]; exact div_self (hw j k).ne'
  }
  exact ⟨P,fun i j k => div_mul_cancel₀ _ (hw j k).ne'⟩

/-- Change section from h·x = 1 to the frequency simplex. -/
private def diagonal (h : I → ℝ) (hh : ∀ i, 0 < h i) : (I → ℝ) ≃ (I → ℝ) where
  toFun x i := h i * x i
  invFun z i := z i / h i
  left_inv x := funext fun i => by dsimp; field_simp [(hh i).ne']
  right_inv z := funext fun i => by dsimp; field_simp [(hh i).ne']

/-- Positive ordered quadratic fields, in arbitrary positive coordinates,
realize all of their positive rays as exactly the simplex fixed points. -/
theorem realize [Nonempty I] (C : Tensor I) (hc : ∀ i j k, 0 < C i j k)
    (h : I → ℝ) (hh : ∀ i, 0 < h i) :
    ∃ P : Model I, Nonempty ({x // ray C h x} ≃ ↥P.fixed) := by
  let A : Tensor I := fun i j k => h i * C i j k / (h j * h k)
  have ha (i j k) : 0 < A i j k := div_pos (mul_pos (hh i) (hc i j k)) (mul_pos (hh j) (hh k))
  obtain ⟨P,hp⟩ := factor A ha
  let e := diagonal h hh
  have he (x : I → ℝ) (i : I) : e x i = h i * x i := rfl
  have eq (x : I → ℝ) (i : I) :
      (∑ j, ∑ k, P.T i j k * P.W j k * e x j * e x k) =
        h i * (∑ j, ∑ k, C i j k * x j * x k) := by
    simp_rw [hp]
    rw [same_form,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [he,he]
    unfold A
    field_simp [(hh j).ne',(hh k).ne']
  refine ⟨P,⟨Equiv.subtypeEquiv e ?_⟩⟩
  intro x
  change ray C h x ↔ e x ∈ P.fixed
  rw [P.fixed_iff]
  constructor
  · rintro ⟨hx,hm,r,hr⟩
    refine ⟨fun i => mul_pos (hh i) (hx i), by simpa only [one_mul,he] using hm, r, ?_⟩
    intro i
    rw [eq,hr,he]
    ring
  · rintro ⟨hx,hm,r,hr⟩
    simp only [one_mul,he] at hm
    refine ⟨fun i => pos_of_mul_pos_right (hx i) (hh i).le,hm,r,?_⟩
    intro i
    apply mul_left_cancel₀ (hh i).ne'
    rw [← eq,hr,he]
    ring

/-- Exact count for every block size. The fixed-point set uses the whole
closed simplex. Positivity and isolation are conclusions. -/
theorem exact_counts {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    Fintype.card (Types k n) = k * (n + 2) + 2 ∧
    ∃ P : Model (Types k n), P.fixed.Finite ∧ isolated P.fixed ∧
      (∀ x ∈ P.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥P.fixed = 2 * (n * 2^(n-1))^k + (2^(k*n) - 1) := by
  letI : NeZero k := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨δ,C,hd,hu,hc,⟨u⟩⟩ := tensor_rays k n
  obtain ⟨P,⟨v⟩⟩ := realize C hc weight weight_pos
  let e := u.trans v
  haveI : Finite (Rays k n δ) := rays_finite hk hn hd hu
  haveI : Finite ↥P.fixed := Finite.of_equiv _ e
  refine ⟨size k n,P,Set.toFinite _,finite_isolated (Set.toFinite _),
    fun _ hx => P.fixed_interior hx,?_⟩
  rw [← Nat.card_congr e,partition hk hn hd hu,zero_count hk hn hd hu,other_count hk hn hd hu]

/-- 1,114,111 isolated fixed points for 20 haplotypes. -/
theorem counterexample20 :
    Fintype.card (Types 1 16) = 20 ∧
    ∃ P : Model (Types 1 16), P.fixed.Finite ∧ isolated P.fixed ∧
      (∀ x ∈ P.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥P.fixed = 1114111 ∧ 2 ^ 20 - 1 < Nat.card ↥P.fixed := by
  obtain ⟨h,P,hf,hi,hp,he⟩ := exact_counts (k:=1) (n:=16) le_rfl (by decide)
  refine ⟨h,P,hf,hi,hp,he,?_⟩
  rw [he]
  decide

/-- Every dimension from 20 onward admits a strict violation. -/
theorem every_dimension {d : ℕ} (hd : 20 ≤ d) :
    Fintype.card (Types 1 (d-4)) = d ∧
    ∃ P : Model (Types 1 (d-4)), P.fixed.Finite ∧ isolated P.fixed ∧
      (∀ x ∈ P.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥P.fixed = (d-3) * 2^(d-4) - 1 ∧ 2^d - 1 < Nat.card ↥P.fixed := by
  obtain ⟨h,P,hf,hi,hp,he⟩ := exact_counts (k:=1) (n:=d-4) le_rfl (by omega)
  have hn : 1 ≤ 2^(d-4) := Nat.one_le_pow _ _ (by decide)
  have hh : Nat.card ↥P.fixed = (d-3) * 2^(d-4)-1 := by
    rw [he,pow_one,one_mul]
    rw [show d-3 = (d-4)+1 by omega, add_mul, one_mul]
    have e : 2 * ((d-4) * 2^(d-4-1)) = (d-4) * 2^(d-4) := by
      rw [mul_left_comm, ← pow_succ', show d-4-1+1=d-4 by omega]
    omega
  refine ⟨by rw [h];omega,P,hf,hi,hp,hh,?_⟩
  rw [hh]
  have ht : 2^d = 16 * 2^(d-4) := by
    rw [show 16=2^4 by decide, ← pow_add,show 4+(d-4)=d by omega]
  have hu : 16 * 2^(d-4) < (d-3) * 2^(d-4) :=
    (mul_lt_mul_of_pos_right (by omega : 16 < d-3) hn)
  omega

/-- Along d = 26k+2 even the main term alone grows as
2·(24·2^23)^k, with ratio 3^k / 2 to 2^d. -/
theorem amplified {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Types k 24) = 26*k+2 ∧
    ∃ P : Model (Types k 24), P.fixed.Finite ∧ isolated P.fixed ∧
      (∀ x ∈ P.fixed, ∀ i, 0 < x i) ∧
      Nat.card ↥P.fixed = 2*(24*2^23)^k + (2^(24*k)-1) ∧
      3^k * 2^(26*k+2) ≤ 2 * Nat.card ↥P.fixed := by
  obtain ⟨h,P,hf,hi,hp,he⟩ := exact_counts (k:=k) (n:=24) hk (by decide)
  rw [mul_comm k 24] at he
  refine ⟨by rw [h,mul_comm k],P,hf,hi,hp,he,?_⟩
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right (2*(24*2^23)^k) (2^(24*k)-1)))
  have H : 3^k * 2^(26*k+2) = 2 * (2*(24*2^23)^k) := by
    rw [pow_add,pow_mul,show 24*2^23 = 3*2^26 by decide,mul_pow]
    ring
  exact H.le

end Transmission

#print Transmission.Model
#print Transmission.simplex
#print Transmission.Model.mean
#print Transmission.Model.g
#print Transmission.Model.fixed
#print Transmission.isolated
#print axioms Transmission.Model.maps_simplex
#print axioms Transmission.realize
#print axioms Transmission.exact_counts
#print axioms Transmission.counterexample20
#print axioms Transmission.every_dimension
#print axioms Transmission.amplified
