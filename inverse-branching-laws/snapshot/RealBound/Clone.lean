import Frontier.Construction
import Bridge.Hit

/-! # Adding labels without changing the inverse count

Take a surjection from the new labels to the original ones. Split each
ordered outcome uniformly over its preimages and copy the parent row to
each clone. Fixed points are constant on every fibre, so they are exactly
the pullbacks of fixed points of the original generating function.
-/
noncomputable section
namespace «GL».Excess
open Unrestricted Finset

namespace Clone
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

private def mult (p : B → A) (a : A) : ℝ :=
  ((univ.filter fun b => p b = a).card : ℝ)

omit [Fintype A] in
private lemma mult_pos {p : B → A} (hp : Function.Surjective p) (a : A) :
    0 < mult p a := by
  obtain ⟨b,rfl⟩ := hp a
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

private lemma split_sum {p : B → A} (hp : Function.Surjective p) (f : A → ℝ) :
    (∑ b, f (p b) / mult p (p b)) = ∑ a, f a := by
  rw [← sum_fiberwise univ p]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ b ∈ univ.filter (fun b => p b = a), f a / mult p a := by
      apply sum_congr rfl
      intro b hb
      rw [(mem_filter.mp hb).2]
    _ = f a := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ (f a) (mult_pos hp a).ne'

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local instance (priority := high) : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a=b)

private theorem copy (L : Law I (Fin 2)) (p : J → I) (s : I → J)
    (hs : Function.LeftInverse p s) :
    ∃ M : Law J (Fin 2), M.b = L.b ∧ Nonempty (L.Upper ≃ M.Upper) := by
  let P := fun w : Fin 2 → J => p ∘ w
  have hp : Function.Surjective P := by
    intro w
    exact ⟨s ∘ w, funext fun i => hs (w i)⟩
  let M : Law J (Fin 2) := {
    b := L.b
    bpos := L.bpos
    p := fun j w => L.p (p j) (P w) / mult P (P w)
    pos := fun j w => div_pos (L.pos _ _) (mult_pos hp _)
    prob := fun j => by rw [split_sum hp (L.p (p j)), L.prob] }
  have pull (x : I → ℝ) (j : J) : M.pgf (x ∘ p) j = L.pgf x (p j) := by
    unfold Law.pgf
    rw [← split_sum hp (fun w => L.p (p j) w * monomial x w)]
    apply congrArg (L.b + ·)
    apply sum_congr rfl
    intro w _
    exact div_mul_eq_mul_div _ _ _
  let f : L.Upper → M.Upper := fun x =>
    ⟨x.val ∘ p, fun j => x.property.1 _, funext fun j =>
      (pull _ j).trans (congrFun x.property.2 _)⟩
  refine ⟨M,rfl,⟨Equiv.ofBijective f ⟨?_,?_⟩⟩⟩
  · intro x y h
    exact Subtype.ext (hs.surjective.injective_comp_right (congrArg Subtype.val h))
  intro y
  let x := y.val ∘ s
  have hrep : x ∘ p = y.val := by
    funext j
    change y.val (s (p j)) = y.val j
    rw [← y.property.2]
    change L.b + ∑ w, L.p (p (s (p j))) (P w) / mult P (P w) * monomial y.val w =
      L.b + ∑ w, L.p (p j) (P w) / mult P (P w) * monomial y.val w
    rw [hs (p j)]
  have hfix : L.pgf x = x := by
    funext i
    have h := pull x (s i)
    rw [hrep, y.property.2, hs i] at h
    exact h.symm
  exact ⟨⟨x,fun i => y.property.1 (s i),hfix⟩,Subtype.ext hrep⟩

end Clone

/-- Any finite inverse count achieved on a nonempty type set also occurs
on any larger finite set of labels, with the same bound on the mean. -/
theorem clone_binary {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J] (L : Law I (Fin 2)) {ε : ℝ} (hw : Witness L ε)
    (hf : Finite {C // GeneralInverse L C}) (hcard : Fintype.card I ≤ Fintype.card J) :
    ∃ M : Law J (Fin 2), Witness M ε ∧ Finite {C // GeneralInverse M C} ∧
      Nat.card {C // GeneralInverse M C} = Nat.card {C // GeneralInverse L C} := by
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨M,hb,⟨e⟩⟩ := Clone.copy L _ s (Function.leftInverse_invFun s.injective)
  have hm := hw.2.1.trans_le (min_le_right _ _)
  have hM : Witness M ε :=
    ⟨hw.1, by rw [hb]; exact hw.2.1, M.admissible (by rw [hb]; exact hm) hw.1⟩
  have hm' := hM.2.1.trans_le (min_le_right _ _)
  let g := ((L.inverseHomeomorph hm).trans (L.actualInverses hm)).trans
    (general_homeomorph L hm).symm
  let g' := ((M.inverseHomeomorph hm').trans (M.actualInverses hm')).trans
    (general_homeomorph M hm').symm
  let h := g'.toEquiv.symm.trans (e.symm.trans g.toEquiv)
  exact ⟨M,hM,Finite.of_injective h h.injective,Nat.card_congr h⟩

end «GL».Excess
