import Transmission

/-!
Transfer from strictly positive quadratic stochastic operators to order-three
multilinear PageRank. The damping factor may be prescribed anywhere in (1/2,1).
-/
noncomputable section
namespace Transmission
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Stochastic solutions of the third-order multilinear PageRank equation. -/
def pageRank (θ : ℝ) (R : Tensor J) (v : J → ℝ) : Set (J → ℝ) :=
  {x | x ∈ simplex J ∧ ∀ i, x i = θ * (∑ j, ∑ k, R i j k * x j * x k) + (1-θ) * v i}

namespace Damping

private def form (A : J → J → ℝ) (x : J → ℝ) :=
  ∑ j, ∑ k, A j k * x j * x k

private theorem constant_form (b : ℝ) (x : J → ℝ) :
    form (fun _ _ => b) x = b * (∑ j, x j)^2 := by
  rw [form, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring

private theorem column_form {T : Tensor J} (h : ∀ j k, ∑ i, T i j k = 1) (x : J → ℝ) :
    (∑ i, form (T i) x) = (∑ j, x j)^2 := by
  rw [← one_mul ((∑ j, x j)^2), ← constant_form 1 x]
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul, ← sum_mul, h]

private theorem rescale (A : I → I → ℝ) (r : ℝ) (u : I → ℝ) :
    form A (fun i => r * u i) = r^2 * form A u := by
  unfold form
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

private theorem fixed_iff (M : Model I) (hW : ∀ i j, M.W i j = 1)
    {u : I → ℝ} (hu : u ∈ simplex I) :
    u ∈ M.fixed ↔ ∀ i, form (M.T i) u = u i := by
  have hm : M.mean u = 1 := by
    unfold Model.mean
    simp only [hW]
    change form (fun _ _ => 1) u = 1
    rw [constant_form, hu.2, one_pow, one_mul]
  have hg (i : I) : M.g u i = form (M.T i) u := by
    simp only [Model.g,hm,hW,mul_one,div_one,form]
  exact ⟨fun h i => (hg i).symm.trans (congrFun h.2 i),
    fun h => ⟨hu,funext fun i => (hg i).trans (h i)⟩⟩

private def mass (x : Option I → ℝ) : ℝ := ∑ i, x (some i)

private theorem slack {x : Option I → ℝ} (hx : x ∈ simplex (Option I)) :
    x none = 1 - mass x := by
  have e := hx.2
  rw [Fintype.sum_option] at e
  unfold mass
  linarith

private theorem active_iff {R : Tensor (Option I)} (hR : ∀ j k, ∑ i, R i j k = 1)
    {v : Option I → ℝ} (hv : v ∈ simplex (Option I)) (θ : ℝ)
    {x : Option I → ℝ} (hx : x ∈ simplex (Option I)) :
    x ∈ pageRank θ R v ↔ ∀ i : I, x (some i) =
      θ * form (R (some i)) x + (1-θ) * v (some i) := by
  refine ⟨fun h i => h.2 (some i), fun h => ⟨hx, ?_⟩⟩
  rintro (_|i)
  · let y := fun j => θ * form (R j) x + (1-θ) * v j
    have ey : (∑ j, y j) = 1 := by
      simp only [y, sum_add_distrib, ← mul_sum, column_form hR, hx.2, hv.2]
      ring
    have em : mass x = mass y := sum_congr rfl fun i _ => h i
    rw [Fintype.sum_option] at ey
    change x none = y none
    rw [slack hx, em]
    unfold mass
    linarith
  exact h i

variable [DecidableEq I]

/-- Entries for active outputs, before adding the uniform positive offset. -/
private def core (M : Model I) (σ c : ℝ) (i : I) : Option I → Option I → ℝ
  | some j, some k => σ * M.T i j k - c
  | some j, none => if i = j then σ else 0
  | none, some k => if i = k then σ else 0
  | none, none => 0

private def trans (M : Model I) (θ σ r c : ℝ) : Tensor (Option I)
  | some i, a, b => core M σ c i a b / θ + c * r^2
  | none, a, b => 1 - ∑ i, (core M σ c i a b / θ + c * r^2)

private def teleport (I : Type) [Fintype I] (r c : ℝ) : Option I → ℝ
  | some _ => c * r^2
  | none => 1 - ∑ _i : I, c * r^2

open Filter Topology
omit [DecidableEq I] in
private theorem parameters (M : Model I) {θ : ℝ} (hθ : 1/2 < θ) (huθ : θ < 1) :
    ∃ σ r c : ℝ, 0 < σ ∧ σ < θ ∧ 0 < r ∧ r < 1 ∧ σ*r = 2*σ-1 ∧
      0 < c ∧ (∀ i j k, c < σ * M.T i j k) ∧ (∑ _i : I, c * r^2) < 1-σ/θ := by
  obtain ⟨σ,hσ,hs⟩ := exists_between hθ
  have hu := hs.trans huθ
  have h₀ : 0 < σ := by linarith
  let r := (2*σ-1)/σ
  have hr : 0 < r := div_pos (by linarith) h₀
  have hr' : r < 1 := (div_lt_one h₀).mpr (by linarith)
  have hθ₀ : 0 < θ := by linarith
  have hsmall : ∀ᶠ c : ℝ in 𝓝 (0:ℝ), ∀ i j k, c < σ * M.T i j k := by
    simp only [eventually_all]
    intro i j k
    exact gt_mem_nhds (mul_pos h₀ (M.transmission_pos i j k))
  have hoff : ∀ᶠ c : ℝ in 𝓝 (0:ℝ), (∑ _i : I, c * r^2) < 1-σ/θ := by
    have hg : ContinuousAt (fun c : ℝ => ∑ _i : I, c * r^2) 0 := by fun_prop
    exact hg.eventually_lt continuousAt_const
      (by simpa using sub_pos.mpr ((div_lt_one hθ₀).mpr hs))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,he⟩ := (hpos.and
    ((hsmall.and hoff).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨σ,r,c,h₀,hs,hr,hr',mul_div_cancel₀ _ h₀.ne',hc,he⟩

private theorem core_form (M : Model I) (σ c : ℝ) (x : Option I → ℝ) (i : I) :
    form (core M σ c i) x =
      σ * form (M.T i) (fun j => x (some j)) - c * (mass x)^2 +
        2*σ*x none*x (some i) := by
  have h : (∑ j : I, ∑ k : I, (σ * M.T i j k - c) * x (some j) * x (some k)) =
      σ * form (M.T i) (fun j => x (some j)) - c * (mass x)^2 := by
    unfold mass
    rw [← constant_form c (fun j => x (some j)), form, form, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [form, Fintype.sum_option]
  simp only [Fintype.sum_option, core, sum_add_distrib, h, ite_mul, zero_mul,
    sum_ite_eq,mem_univ,if_true]
  ring

private theorem valid (M : Model I) {θ σ r c : ℝ} (hs : 0 < σ) (hsθ : σ < θ)
    (hr : 0 < r) (hc : 0 < c) (hsmall : ∀ i j k, c < σ * M.T i j k)
    (hoff : (∑ _i : I, c * r^2) < 1-σ/θ) :
    let R := trans M θ σ r c
    let v := teleport I r c
    (∀ i j k, 0 < R i j k) ∧ (∀ i j k, R i j k = R i k j) ∧
    (∀ j k, ∑ i, R i j k = 1) ∧ v ∈ simplex (Option I) ∧ (∀ i, 0 < v i) := by
  have hθ : 0 < θ := hs.trans hsθ
  have hcore (i : I) (a b : Option I) : 0 ≤ core M σ c i a b := by
    cases a <;> cases b <;> simp only [core]
    · exact le_rfl
    · split <;> first | exact hs.le | exact le_rfl
    · split <;> first | exact hs.le | exact le_rfl
    · exact sub_nonneg.mpr (hsmall _ _ _).le
  have hsum (a b : Option I) : (∑ i, core M σ c i a b) ≤ σ := by
    cases a <;> cases b
    · simpa [core] using hs.le
    · simp [core]
    · simp [core]
    · simp only [core, sum_sub_distrib, ← mul_sum, M.stochastic, mul_one]
      exact sub_le_self _ (sum_nonneg fun i _ => hc.le)
  have sym (i : I) (a b : Option I) : core M σ c i a b = core M σ c i b a := by
    cases a <;> cases b <;> simp only [core]
    rw [M.transmission_symmetric]
  have hv (i : Option I) : 0 < teleport I r c i := by
    cases i <;> rw [teleport]
    · linarith [div_pos hs hθ]
    · positivity
  refine ⟨?_,?_,?_,⟨fun i => (hv i).le, ?_⟩,hv⟩
  · rintro (_|i) j k
    · rw [trans, sum_add_distrib, ← sum_div]
      linarith [div_le_div_of_nonneg_right (hsum j k) hθ.le]
    · rw [trans]
      exact add_pos_of_nonneg_of_pos (div_nonneg (hcore _ _ _) hθ.le) (by positivity)
  · rintro (_|i) j k
    · rw [trans,trans]
      apply congrArg (1 - ·)
      exact sum_congr rfl fun i _ => by rw [sym i j k]
    · rw [trans,trans,sym]
  · intro a b
    rw [Fintype.sum_option]
    simp only [trans]
    ring
  · rw [Fintype.sum_option]
    simp only [teleport]
    ring

private theorem active_form (M : Model I) {θ : ℝ} (hθ : 0 < θ) (σ r c : ℝ)
    {x : Option I → ℝ} (hx : x ∈ simplex (Option I)) (i : I) :
    θ * form (trans M θ σ r c (some i)) x + (1-θ) * teleport I r c (some i) =
      σ * form (M.T i) (fun j => x (some j)) + 2*σ*x none*x (some i)
        + c * (r^2 - (mass x)^2) := by
  have h : form (trans M θ σ r c (some i)) x =
      form (core M σ c i) x / θ + form (fun _ _ => c * r^2) x := by
    unfold form
    simp only [trans,add_mul,div_mul_eq_mul_div,sum_add_distrib,← sum_div]
  rw [h, constant_form, hx.2, core_form, teleport]
  field_simp
  ring

omit [DecidableEq I] in
private theorem mass_eq [Nonempty I] (M : Model I) {σ r c : ℝ}
    (hs : 0 < σ) (hr : 0 < r) (he : σ * r = 2 * σ - 1) (hc : 0 < c)
    {x : Option I → ℝ} (hx : x ∈ simplex (Option I))
    (ha : ∀ i, x (some i) =
      σ * form (M.T i) (fun j => x (some j)) + 2*σ*x none*x (some i)
        + c * (r^2 - (mass x)^2)) :
    mass x = r := by
  have ht : 0 ≤ mass x := sum_nonneg fun i _ => hx.1 _
  have hh : 0 < ∑ _i : I, c := sum_pos (fun i _ => hc) univ_nonempty
  have h : mass x = σ * (mass x)^2 + 2 * σ * (1 - mass x) * mass x +
      (∑ _i : I, c) * (r^2 - (mass x)^2) := by
    have u := congrArg (fun f : I → ℝ => ∑ i, f i) (funext ha)
    simp only [sum_add_distrib,← sum_mul,← mul_sum,column_form M.stochastic,slack hx] at u
    exact u
  have hz : (r - mass x) * (σ * mass x + (∑ _i : I, c) * (r + mass x)) = 0 := by
    linear_combination -h + mass x * he
  have hp : 0 < σ * mass x + (∑ _i : I, c) * (r + mass x) := by positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')).symm

private theorem page_iff [Nonempty I] (M : Model I) {θ σ r c : ℝ} (hθ : 0 < θ)
    (hs : 0 < σ) (hr : 0 < r) (he : σ * r = 2 * σ - 1) (hc : 0 < c)
    (hR : ∀ j k, ∑ i, trans M θ σ r c i j k = 1)
    (hv : teleport I r c ∈ simplex (Option I)) {x : Option I → ℝ}
    (hx : x ∈ simplex (Option I)) :
    x ∈ pageRank θ (trans M θ σ r c) (teleport I r c) ↔
      mass x = r ∧ ∀ i, form (M.T i) (fun j => x (some j)) = r * x (some i) := by
  rw [active_iff hR hv θ hx]
  simp only [active_form M hθ σ r c hx]
  have hh (hz : mass x = r) (i : I) :
      x (some i) = σ * form (M.T i) (fun j => x (some j)) + 2*σ*x none*x (some i)
        + c * (r^2 - (mass x)^2) ↔
      form (M.T i) (fun j => x (some j)) = r * x (some i) := by
    rw [slack hx,hz]
    let f := form (M.T i) (fun j => x (some j))
    have e : x (some i) - (σ * f + 2*σ*(1-r)*x (some i) + c*(r^2-r^2)) =
        -σ * (f - r*x (some i)) := by
      linear_combination x (some i) * he
    rw [← sub_eq_zero, e,mul_eq_zero,or_iff_right (neg_ne_zero.mpr hs.ne'),sub_eq_zero]
  constructor
  · intro h
    have hz := mass_eq M hs hr he hc hx h
    exact ⟨hz,fun i => (hh hz i).mp (h i)⟩
  exact fun h i => (hh h.1 i).mpr (h.2 i)

private def push (r : ℝ) (u : I → ℝ) : Option I → ℝ
  | none => 1-r
  | some i => r*u i

omit [DecidableEq I] in
private theorem push_mem {u : I → ℝ} (hu : u ∈ simplex I)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    push r u ∈ simplex (Option I) ∧ mass (push r u) = r := by
  have hm : mass (push r u) = r := by
    simp only [mass,push,← mul_sum,hu.2,mul_one]
  refine ⟨⟨?_,?_⟩,hm⟩
  · rintro (_|i)
    · exact (sub_pos.mpr hr').le
    · exact mul_nonneg hr.le (hu.1 i)
  rw [Fintype.sum_option]
  change 1-r+mass (push r u) = 1
  rw [hm,sub_add_cancel]

private theorem correspondence [Nonempty I] (M : Model I) (hW : ∀ i j, M.W i j = 1)
    {θ σ r c : ℝ} (hθ : 0 < θ) (hs : 0 < σ) (hr : 0 < r) (hr' : r < 1)
    (he : σ * r = 2 * σ - 1) (hc : 0 < c)
    (hR : ∀ j k, ∑ i, trans M θ σ r c i j k = 1)
    (hv : teleport I r c ∈ simplex (Option I)) :
    Nonempty (↥M.fixed ≃ ↥(pageRank θ (trans M θ σ r c) (teleport I r c))) := by
  let S := pageRank θ (trans M θ σ r c) (teleport I r c)
  have equiv (u : I → ℝ) (hu : u ∈ simplex I) : push r u ∈ S ↔ u ∈ M.fixed := by
    obtain ⟨hx,hm⟩ := push_mem hu hr hr'
    unfold S
    rw [page_iff M hθ hs hr he hc hR hv hx,
      and_iff_right hm, fixed_iff M hW hu]
    apply forall_congr'
    intro i
    change form (M.T i) (fun j => r * u j) = r * (r * u i) ↔ _
    rw [rescale, ← mul_assoc, ← sq, mul_right_inj' (pow_ne_zero 2 hr.ne')]
  let f : ↥M.fixed → ↥S := fun u =>
    ⟨push r u.val, (equiv u.val u.property.1).mpr u.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u v huv
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ hr.ne' (congrFun (congrArg Subtype.val huv) (some i))
  intro x
  have hx := x.property.1
  have hm := ((page_iff M hθ hs hr he hc hR hv hx).mp x.property).1
  let u : I → ℝ := fun i => x.val (some i) / r
  have hu : u ∈ simplex I := by
    refine ⟨fun i => div_nonneg (hx.1 _) hr.le, ?_⟩
    unfold u
    rw [← sum_div]
    exact (div_eq_one_iff_eq hr.ne').mpr hm
  have e : push r u = x.val := by
    funext a
    cases a with
    | none => rw [push, slack hx, hm]
    | some i => exact mul_div_cancel₀ _ hr.ne'
  refine ⟨⟨u,(equiv u hu).mp ?_⟩, Subtype.ext e⟩
  rw [e]
  exact x.property

end Damping

open Damping

/-- For every prescribed 1/2 < θ < 1, the entire stochastic solution set of an
order-three multilinear PageRank problem with strictly positive symmetric
transition probabilities and strictly positive teleportation realizes exactly
the fixed points of the given positive constant-fitness model. -/
theorem damp [Nonempty I] (M : Model I) (hW : ∀ i j, M.W i j = 1)
    {θ : ℝ} (hθ : 1/2 < θ) (hu : θ < 1) :
    ∃ (R : Tensor (Option I)) (v : Option I → ℝ),
      (∀ i j k, 0 < R i j k) ∧ (∀ i j k, R i j k = R i k j) ∧
      (∀ j k, ∑ i, R i j k = 1) ∧ v ∈ simplex (Option I) ∧ (∀ i, 0 < v i) ∧
      Nonempty (↥M.fixed ≃ ↥(pageRank θ R v)) := by
  classical
  obtain ⟨σ,r,c,hs,hsθ,hr,hr',he,hc,hsmall,hoff⟩ := parameters M hθ hu
  obtain ⟨hp,hsym,hR,hv,hv'⟩ := valid M hs hsθ hr hc hsmall hoff
  exact ⟨_,_,hp,hsym,hR,hv,hv',correspondence M hW (by linarith) hs hr hr' he hc hR hv⟩

/-- All stochastic solutions are positive. The set is finite and isolated
when the original fixed-point set is finite, with exactly the same count. -/
theorem damped_count [Nonempty I] (M : Model I) (hW : ∀ i j, M.W i j = 1)
    (hf : M.fixed.Finite) {θ : ℝ} (hθ : 1/2 < θ) (hu : θ < 1) :
    ∃ (R : Tensor (Option I)) (v : Option I → ℝ),
      (∀ i j k, 0 < R i j k) ∧ (∀ i j k, R i j k = R i k j) ∧
      (∀ j k, ∑ i, R i j k = 1) ∧ v ∈ simplex (Option I) ∧ (∀ i, 0 < v i) ∧
      (pageRank θ R v).Finite ∧ isolated (pageRank θ R v) ∧
      (∀ x ∈ pageRank θ R v, ∀ i, 0 < x i) ∧
      Nat.card ↥(pageRank θ R v) = Nat.card ↥M.fixed := by
  obtain ⟨R,v,hp,hsym,hR,hv,hv',⟨e⟩⟩ := damp M hW hθ hu
  haveI : Finite ↥M.fixed := hf.to_subtype
  haveI : Finite ↥(pageRank θ R v) := Finite.of_equiv _ e
  refine ⟨R,v,hp,hsym,hR,hv,hv',Set.toFinite _,finite_isolated (Set.toFinite _),
    ?_,(Nat.card_congr e).symm⟩
  intro x hx i
  rw [hx.2 i]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
    (sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hp i j k).le (hx.1.1 j)) (hx.1.1 k)))
    (mul_pos (sub_pos.mpr hu) (hv' i))

end Transmission

#print Transmission.pageRank
#print axioms Transmission.damp
#print axioms Transmission.damped_count
