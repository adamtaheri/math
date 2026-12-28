import Transmission

/-! # Removing selection by adjoining one type

A strict, parent-symmetric quadratic stochastic operator represents every
strictly positive selection model. Its real fixed points are in bijection
with those of the given model. The construction does not require finiteness.
-/
noncomputable section
namespace Transmission.Lift
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

def bil (A : I → I → ℝ) (x y : I → ℝ) := ∑ j, ∑ k, A j k * x j * y k
def total (x : I → ℝ) := ∑ j, x j

lemma bil_mono {A B : I → I → ℝ} (h : ∀ j k, A j k ≤ B j k)
    {x y : I → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    bil A x y ≤ bil B x y :=
  sum_le_sum fun j _ => sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h j k) (hx j)) (hy k)

lemma bil_const (c : ℝ) (x y : I → ℝ) :
    bil (fun _ _ => c) x y = c * total x * total y := by
  unfold bil total
  rw [mul_sum _ _ c,sum_mul]
  simp only [mul_sum]

lemma bil_swap (A : I → I → ℝ) (x y : I → ℝ) :
    bil (fun j k => A k j) x y = bil A y x := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma bil_scale (A : I → I → ℝ) (x : I → ℝ) (s : ℝ) :
    bil A (fun i => s*x i) (fun i => s*x i) = s^2 * bil A x x := by
  simp only [bil, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma bil_sum (A : J → I → I → ℝ) (x y : I → ℝ) :
    (∑ i, bil (A i) x y) = bil (fun j k => ∑ i, A i j k) x y := by
  unfold bil
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [sum_mul]

private lemma swap4 (f : J → J → I → I → ℝ) :
    (∑ j, ∑ k, ∑ i, ∑ l, f j k i l) = ∑ i, ∑ l, ∑ j, ∑ k, f j k i l := by
  calc
    _ = ∑ j, ∑ i, ∑ k, ∑ l, f j k i l := sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f j k i l := sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, f j k i l :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

lemma bil_comp (A : I → I → ℝ) (r : J → I → ℝ) (Y : J → ℝ) :
    bil (fun j k => bil A (r j) (r k)) Y Y =
    bil A (fun i => ∑ j, r j i * Y j) (fun i => ∑ j, r j i * Y j) := by
  unfold bil
  simp only [sum_mul]
  rw [swap4]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  rw [mul_sum _ _ (A i l),sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def coeff (P : Model I) (e : ℝ) : Tensor I :=
  fun i j k => e * (P.T i j k * P.W j k)

lemma coeff_sum (P : Model I) (e : ℝ) (j k : I) :
    (∑ i, coeff P e i j k) = e * P.W j k := by
  simp only [coeff, ← mul_sum, ← sum_mul, P.stochastic, one_mul]

lemma coeff_eval (P : Model I) (e : ℝ) {u : I → ℝ} (hu : u ∈ simplex I) (i : I) :
    bil (coeff P e i) u u = (e * P.mean u) * P.g u i := by
  have h := P.mean_positive hu
  rw [Model.g, mul_assoc, mul_div_cancel₀ _ h.ne']
  simp only [bil, coeff, mul_sum, mul_assoc]

structure Bounds (P : Model I) (e b : ℝ) : Prop where
  ep : 0 < e
  bp : 0 < b
  upper : ∀ j k, e * P.W j k ≤ 1/8
  lower : ∀ i j k, 2*b ≤ coeff P e i j k

variable {P : Model I} {e b : ℝ}

theorem parameters [Nonempty I] (P : Model I) : ∃ e b, Bounds P e b := by
  obtain ⟨⟨a,c⟩,_,h⟩ := exists_max_image (univ : Finset (I × I))
    (fun p => P.W p.1 p.2) univ_nonempty
  let e := (1/8) / P.W a c
  have ep : 0 < e := div_pos (by norm_num) (P.fitness_pos _ _)
  obtain ⟨⟨i,j,k⟩,_,g⟩ := exists_min_image (univ : Finset (I × I × I))
    (fun p => coeff P e p.1 p.2.1 p.2.2) univ_nonempty
  refine ⟨e, coeff P e i j k / 2, ep, ?_, ?_, ?_⟩
  · exact div_pos (mul_pos ep (mul_pos (P.transmission_pos _ _ _) (P.fitness_pos _ _))) (by norm_num)
  · intro j k
    refine (mul_le_mul_of_nonneg_left (h (j,k) (mem_univ _)) ep.le).trans ?_
    exact le_of_eq (div_mul_cancel₀ _ (P.fitness_pos a c).ne')
  · intro l m n
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact g (l,m,n) (mem_univ _)

def rho (I : Type) [Fintype I] (b : ℝ) := (Fintype.card I : ℝ)*b

lemma Bounds.rho_bound [Nonempty I] (H : Bounds P e b) : 0 ≤ rho I b ∧ rho I b ≤ 1/16 := by
  have h := H.bp
  refine ⟨by unfold rho; positivity,?_⟩
  obtain ⟨j⟩ := ‹Nonempty I›
  have hs := sum_le_sum (s:=univ) (fun i _ => H.lower i j j)
  rw [sum_const, card_univ, nsmul_eq_mul, coeff_sum] at hs
  unfold rho
  linarith [H.upper j j]

def col (b : ℝ) (j : Option I) (i : I) : ℝ := (if j = some i then 1 else 0) + b

lemma col_total (b : ℝ) (j : Option I) :
    total (col b j) = (if j = none then 0 else 1) + rho I b := by
  cases j <;> simp [total,col,rho,sum_add_distrib]

omit [Fintype I] in
lemma col_ge (b : ℝ) (j : Option I) (i : I) : b ≤ col b j i := by
  unfold col
  split <;> linarith

def L (s : ℝ) := 3/2 - 3/4*s

def out (P : Model I) (e b : ℝ) (i : I) (j k : Option I) : ℝ :=
  bil (coeff P e i) (col b j) (col b k) +
    (L (total (col b j)) * col b k i + L (total (col b k)) * col b j i) / 2 - b

lemma out_symm (P : Model I) (e b : ℝ) (i : I) (j k : Option I) :
    out P e b i j k = out P e b i k j := by
  have h : (fun a c => coeff P e i c a) = coeff P e i := by
    funext a c
    simp only [coeff,P.transmission_symmetric i c a,P.fitness_symmetric c a]
  have h' := bil_swap (coeff P e i) (col b j) (col b k)
  rw [h] at h'
  unfold out
  rw [h',add_comm (L _ * _)]

variable [Nonempty I]

lemma Bounds.out_pos (H : Bounds P e b) (i : I) (j k : Option I) :
    0 < out P e b i j k := by
  obtain ⟨hr, hr'⟩ := H.rho_bound
  have hl (l : Option I) : 0 ≤ L (total (col b l)) := by
    rw [col_total,L]
    split <;> linarith
  have hg (l : Option I) (m : I) := H.bp.le.trans (col_ge b l m)
  have ha := bil_mono (H.lower i) (hg j) (hg k)
  rw [bil_const] at ha
  have hb : 0 < 2 * total (col b j) * total (col b k) +
      (L (total (col b j)) + L (total (col b k))) / 2 - 1 := by
    simp only [col_total,L]
    split_ifs <;> nlinarith [sq_nonneg (rho I b)]
  unfold out
  linarith only [ha, mul_pos H.bp hb, mul_le_mul_of_nonneg_left (col_ge b k i) (hl j),
    mul_le_mul_of_nonneg_left (col_ge b j i) (hl k)]

lemma Bounds.out_sum (H : Bounds P e b) (j k : Option I) :
    (∑ i, out P e b i j k) < 1 := by
  obtain ⟨hr, hr'⟩ := H.rho_bound
  have hg (l : Option I) (m : I) := H.bp.le.trans (col_ge b l m)
  have ha := bil_mono H.upper (hg j) (hg k)
  rw [bil_const] at ha
  have hb : 1/8 * total (col b j) * total (col b k) +
      (L (total (col b j))*total (col b k) + L (total (col b k))*total (col b j))/2 -
      rho I b < 1 := by
    simp only [col_total,L]
    split_ifs <;> nlinarith [sq_nonneg (rho I b)]
  unfold out
  rw [sum_sub_distrib, sum_add_distrib, bil_sum, ← sum_div, sum_add_distrib,
    ← mul_sum, ← mul_sum, sum_const, card_univ,nsmul_eq_mul]
  simp_rw [coeff_sum]
  exact lt_of_le_of_lt (sub_le_sub (add_le_add ha le_rfl) le_rfl) hb

def lifted (H : Bounds P e b) : Model (Option I) where
  W := fun _ _ => 1
  T i j k := match i with
    | some l => out P e b l j k
    | none => 1 - ∑ l, out P e b l j k
  fitness_pos := fun _ _ => zero_lt_one
  transmission_pos := by
    rintro (_|l) j k
    · exact sub_pos.mpr (H.out_sum _ _)
    · exact H.out_pos _ _ _
  fitness_symmetric := fun _ _ => rfl
  transmission_symmetric := by
    rintro (_|l) j k
    · exact congrArg (fun x => 1 - x) (sum_congr rfl fun i _ => out_symm P e b i j k)
    · exact out_symm P e b l j k
  stochastic := by
    intro j k
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _


omit [Nonempty I] in
lemma bil_formula (A : I → I → ℝ) (l r x : I → ℝ) (b : ℝ) :
    bil (fun j k => A j k + (l j*r k + l k*r j)/2 - b) x x =
    bil A x x + (∑ j, l j*x j)*(∑ k, r k*x k) - b*total x*total x := by
  have h : bil (fun j k => l j * r k) x x = (∑ j, l j*x j)*(∑ k, r k*x k) := by
    unfold bil
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have g := (bil_swap (fun j k => l j*r k) x x).trans h
  have hc := bil_const b x x
  unfold bil at *
  simp only [sub_mul,add_mul,div_mul_eq_mul_div,sum_sub_distrib,sum_add_distrib,←sum_div]
  rw [h,g,hc]
  ring

omit [Nonempty I] in
lemma col_eval {Y : Option I → ℝ} (hy : Y ∈ simplex (Option I)) (b : ℝ) (i : I) :
    (∑ j, col b j i * Y j) = Y (some i) + b := by
  simp only [col, add_mul, sum_add_distrib, ← mul_sum, hy.2, mul_one]
  simp

omit [Nonempty I] in
lemma L_eval {Y : Option I → ℝ} (hy : Y ∈ simplex (Option I)) (b : ℝ) :
    (∑ j, L (total (col b j)) * Y j) = L (total (fun i => Y (some i) + b)) := by
  have ht : (∑ j, total (col b j) * Y j) = total (fun i => Y (some i) + b) := by
    simp only [total, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => col_eval hy b i
  simp only [L, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hy.2, ht, mul_one]

theorem eval (H : Bounds P e b) {Y : Option I → ℝ} (hy : Y ∈ simplex (Option I)) (i : I) :
    let x := fun l => Y (some l) + b
    (lifted H).g Y (some i) = bil (coeff P e i) x x + L (total x) * x i - b := by
  intro x
  have h : total Y = 1 := hy.2
  have hm : (lifted H).mean Y = 1 := by
    change bil (fun _ _ => 1) Y Y = 1
    rw [bil_const,h,mul_one,mul_one]
  rw [Model.g,hm,div_one]
  change (∑ j, ∑ k, out P e b i j k * 1 * Y j * Y k) = _
  simp only [mul_one]
  have hf := bil_formula (fun j k => bil (coeff P e i) (col b j) (col b k))
    (fun j => L (total (col b j))) (fun k => col b k i) Y b
  rw [bil_comp, L_eval hy, col_eval hy, h, mul_one,mul_one] at hf
  simp_rw [col_eval hy] at hf
  exact hf

omit [Nonempty I] in
lemma simplex_ext {Y Z : Option I → ℝ} (hy : Y ∈ simplex (Option I))
    (hz : Z ∈ simplex (Option I)) (h : ∀ i, Y (some i) = Z (some i)) : Y = Z := by
  have he := hy.2.trans hz.2.symm
  rw [Fintype.sum_option, Fintype.sum_option, sum_congr rfl (fun i _ => h i)] at he
  funext i
  cases i
  · exact add_right_cancel he
  · exact h _

omit [Nonempty I] in
lemma Bounds.mean_le (H : Bounds P e b) {u : I → ℝ} (hu : u ∈ simplex I) :
    e * P.mean u ≤ 1/8 := by
  have h := bil_mono H.upper hu.1 hu.1
  rw [bil_const, show total u = 1 from hu.2, mul_one, mul_one] at h
  simpa only [bil, Model.mean, mul_sum, mul_assoc] using h

def scale (P : Model I) (e : ℝ) (u : I → ℝ) := (1/2) / (3/4 - e * P.mean u)

omit [Nonempty I] in
lemma Bounds.scale_bound (H : Bounds P e b) {u : I → ℝ} (hu : u ∈ simplex I) :
    2/3 ≤ scale P e u ∧ scale P e u ≤ 4/5 := by
  have hm := H.mean_le hu
  have hp := mul_pos H.ep (P.mean_positive hu)
  have hd : 0 < 3/4 - e * P.mean u := by linarith
  rw [scale, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith

/-- The two independent fixed-point conditions are the original frequency
equation and a uniquely solvable scalar equation. -/
theorem fixed_iff (H : Bounds P e b) {Y : Option I → ℝ} (hy : Y ∈ simplex (Option I))
    {u : I → ℝ} (hu : u ∈ simplex I) {s : ℝ} (hs : 0 < s)
    (hx : ∀ i, Y (some i) + b = s * u i) :
    Y ∈ (lifted H).fixed ↔ u ∈ P.fixed ∧ s = scale P e u := by
  have he (i : I) : (lifted H).g Y (some i) = Y (some i) ↔
      s * (e * P.mean u) * P.g u i = (3/4*s - 1/2) * u i := by
    rw [eval H hy]
    dsimp only
    rw [show (fun i => Y (some i) + b) = (fun i => s*u i) from funext hx,
      bil_scale, coeff_eval P e hu, hx, total, ← mul_sum, hu.2, mul_one, L]
    constructor
    · intro hg
      apply mul_left_cancel₀ hs.ne'
      linear_combination hg + hx i
    · intro hg
      linear_combination s*hg - hx i
  have hm := H.mean_le hu
  have hd : 0 < 3/4 - e * P.mean u := by linarith
  have ha : s = scale P e u ↔ s*(e * P.mean u) = 3/4*s - 1/2 := by
    rw [scale, eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith
  rw [ha]
  constructor
  · intro h
    have hg (i : I) := (he i).mp (congrFun h.2 (some i))
    have hc := sum_congr (s₁:=univ) rfl (fun i _ => hg i)
    rw [← mul_sum, ← mul_sum, (P.maps_simplex hu).2, hu.2, mul_one, mul_one] at hc
    refine ⟨⟨hu,funext fun i => ?_⟩, hc⟩
    apply mul_left_cancel₀ (mul_pos hs (mul_pos H.ep (P.mean_positive hu))).ne'
    exact (hg i).trans (congrArg (· * u i) hc.symm)
  · rintro ⟨h,hc⟩
    refine ⟨hy, simplex_ext ((lifted H).maps_simplex hy) hy fun i => (he i).mpr ?_⟩
    rw [h.2,hc]

def encode (P : Model I) (e b : ℝ) (u : I → ℝ) : Option I → ℝ
  | some i => scale P e u * u i - b
  | none => 1 - scale P e u + rho I b

lemma encode_simplex (H : Bounds P e b) {u : I → ℝ} (hu : u ∈ P.fixed) :
    encode P e b u ∈ simplex (Option I) := by
  obtain ⟨hl,hh⟩ := H.scale_bound hu.1
  constructor
  · rintro (_|i)
    · rw [encode]
      linarith [H.rho_bound.1]
    · have hm := bil_mono (H.lower i) hu.1.1 hu.1.1
      rw [bil_const, show total u = 1 from hu.1.2, mul_one, mul_one, coeff_eval P e hu.1, hu.2] at hm
      rw [encode]
      linarith only [hm, H.bp, mul_le_mul_of_nonneg_right ((H.mean_le hu.1).trans
        ((show (1:ℝ)/8 ≤ 2/3 by norm_num).trans hl)) (hu.1.1 i)]
  · rw [Fintype.sum_option]
    simp only [encode, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hu.1.2, rho]
    ring

theorem encode_mem (H : Bounds P e b) {u : I → ℝ} (hu : u ∈ P.fixed) :
    encode P e b u ∈ (lifted H).fixed := by
  have hp : 0 < scale P e u := by linarith [(H.scale_bound hu.1).1]
  exact (fixed_iff H (encode_simplex H hu) hu.1 hp
    (fun i => by rw [encode, sub_add_cancel])).mpr ⟨hu,rfl⟩

theorem encode_bijective (H : Bounds P e b) :
    Function.Bijective (fun u : ↥P.fixed =>
      (⟨encode P e b u.val, encode_mem H u.property⟩ : ↥(lifted H).fixed)) := by
  constructor
  · intro u v h
    have he := congrArg Subtype.val h
    change encode P e b u.val = encode P e b v.val at he
    have hs := congrFun he none
    simp only [encode,add_left_inj,sub_right_inj] at hs
    apply Subtype.ext
    funext i
    have hi := congrFun he (some i)
    simp only [encode,hs,sub_left_inj] at hi
    have hp : 0 < scale P e v.val := by linarith [(H.scale_bound v.property.1).1]
    exact mul_left_cancel₀ hp.ne' hi
  · rintro ⟨Y,hY⟩
    let x := fun i => Y (some i) + b
    have hx (i : I) : 0 < x i := add_pos_of_nonneg_of_pos (hY.1.1 _) H.bp
    let s := total x
    have hs : 0 < s := sum_pos (fun i _ => hx i) univ_nonempty
    let u := fun i => x i / s
    have hu : u ∈ simplex I := by
      refine ⟨fun i => (div_pos (hx i) hs).le, ?_⟩
      unfold u
      rw [←sum_div]
      exact div_self hs.ne'
    have he (i : I) : Y (some i) + b = s * u i := (mul_div_cancel₀ (x i) hs.ne').symm
    obtain ⟨hf,hc⟩ := (fixed_iff H hY.1 hu hs he).mp hY
    refine ⟨⟨u,hf⟩,Subtype.ext (simplex_ext (encode_simplex H hf) hY.1 fun i => ?_)⟩
    change scale P e u * u i - b = Y (some i)
    rw [←hc,←he,add_sub_cancel_right]

/-- A strictly positive model with selection on I has exactly the same
fixed-point set, up to bijection, as one with all fitnesses 1 on Option I. -/
theorem remove_selection (P : Model I) :
    ∃ Q : Model (Option I), (∀ j k, Q.W j k = 1) ∧ Nonempty (↥P.fixed ≃ ↥Q.fixed) := by
  obtain ⟨e,b,H⟩ := parameters P
  exact ⟨lifted H,fun _ _ => rfl,⟨Equiv.ofBijective _ (encode_bijective H)⟩⟩

end Transmission.Lift

#print axioms Transmission.Lift.remove_selection
