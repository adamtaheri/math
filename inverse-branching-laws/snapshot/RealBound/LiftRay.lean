import RealBound.Lift

/-! Normalization of positive eigenrays by any strictly positive linear functional. -/
noncomputable section
namespace «GL».Excess

open Finset

variable {I : Type} [Fintype I]

/-- A positive eigenvector on the chosen affine section. -/
def ray (C : I → I → I → ℝ) (w x : I → ℝ) :=
  (∀ i, 0 < x i) ∧ (∑ i, w i * x i) = 1 ∧
    ∃ r : ℝ, ∀ i, (∑ j, ∑ k, C i j k * x j * x k) = r * x i

namespace Rays

private def form (C : I → I → I → ℝ) (x : I → ℝ) (i : I) :=
  ∑ j, ∑ k, C i j k * x j * x k

private abbrev Roots (C : I → I → I → ℝ) :=
  {x : I → ℝ // (∀ i, 0 < x i) ∧ form C x = x}

private def mass (w x : I → ℝ) := ∑ i, w i * x i

private lemma mass_div (w x : I → ℝ) (r : ℝ) :
    mass w (fun i => x i/r) = mass w x/r := by
  simp only [mass, ← mul_div_assoc, sum_div]

private lemma form_div (C : I → I → I → ℝ) (x : I → ℝ) (r : ℝ) (i : I) :
    form C (fun j => x j/r) i = form C x i / r^2 := by
  simp only [form, sum_div]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

variable [Nonempty I] (C : I → I → I → ℝ) (hp : ∀ i j k, 0 < C i j k)
    (w : I → ℝ) (hw : ∀ i, 0 < w i)

include hw in
private lemma mass_pos (x : Roots C) : 0 < mass w x.val :=
  sum_pos (fun i _ => mul_pos (hw i) (x.property.1 i)) univ_nonempty

include hw in
private lemma normalize_spec (x : Roots C) :
    ray C w (fun i => x.val i / mass w x.val) := by
  have hm := mass_pos C w hw x
  refine ⟨fun i => div_pos (x.property.1 i) hm, ?_, 1 / mass w x.val, ?_⟩
  · change mass w _ = _
    rw [mass_div, div_self hm.ne']
  intro i
  change form C _ i = _
  rw [form_div, x.property.2]
  ring

private def normalize (x : Roots C) : {y // ray C w y} :=
  ⟨_, normalize_spec C w hw x⟩

include hw in
private lemma normalized_mass (x : Roots C) :
    mass w (form C (normalize C w hw x).val) = 1 / mass w x.val := by
  have hf : form C (normalize C w hw x).val = fun i => x.val i / (mass w x.val)^2 := by
    funext i
    change form C (fun i => x.val i / mass w x.val) i = _
    rw [form_div, x.property.2]
  rw [hf, mass_div]
  have hm := mass_pos C w hw x
  field_simp

include hp hw in
private lemma bijective : Function.Bijective (normalize C w hw) := by
  constructor
  · intro x y h
    have hm : 1 / mass w x.val = 1 / mass w y.val := by
      rw [← normalized_mass C w hw, ← normalized_mass C w hw, h]
    have he : mass w x.val = mass w y.val := by simpa using hm
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val h) i
    change x.val i / mass w x.val = y.val i / mass w y.val at hi
    rw [← he] at hi
    exact (div_left_inj' (mass_pos C w hw x).ne').mp hi
  · rintro ⟨y, hy, h1, r, h⟩
    have hr : 0 < r := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hq : 0 < r * y i := by
        rw [← h]
        exact sum_pos (fun j _ => sum_pos (fun k _ =>
          mul_pos (mul_pos (hp i j k) (hy j)) (hy k)) univ_nonempty) univ_nonempty
      exact pos_of_mul_pos_left hq (hy i).le
    have hf : form C (fun i => y i/r) = fun i => y i/r := by
      funext i
      rw [form_div, show form C y i = r * y i from h i]
      field_simp
    refine ⟨⟨_, fun i => div_pos (hy i) hr, hf⟩, ?_⟩
    apply Subtype.ext
    funext i
    change y i/r / mass w (fun j => y j/r) = y i
    rw [mass_div, show mass w y = 1 from h1]
    field_simp

end Rays

/-- Every positive eigenray contributes exactly one upper fixed point, and
the expected number of children can be made arbitrarily small. -/
theorem ray_binary [DecidableEq I] [Nonempty I] (C : I → I → I → ℝ)
    (hp : ∀ i j k, 0 < C i j k) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hx : ∃ x, ray C w x) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Law I (Fin 2), Witness L ε ∧ Nonempty ({x // ray C w x} ≃ L.Upper) := by
  let e := Equiv.ofBijective _ (Rays.bijective C hp w hw)
  obtain ⟨x, hx⟩ := hx
  let z := e.symm ⟨x, hx⟩
  obtain ⟨L, hw', ⟨g⟩⟩ := lift_binary C hp z.val z.property.1 z.property.2 hε
  exact ⟨L, hw', ⟨e.symm.trans g⟩⟩

end «GL».Excess
