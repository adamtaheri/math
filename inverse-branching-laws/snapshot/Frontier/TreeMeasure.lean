import Frontier.Tree
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Path measures from consistent masses

Partition the half-open unit interval into intervals of the prescribed lengths,
subdividing each interval according to its children. Every point determines a
unique path, including points at subdivision boundaries. -/

noncomputable section
namespace «GL».Tree
open MeasureTheory Set
open scoped Classical

private structure Tiles {A : Type} (s : Finset A) (U : Set ℝ) (J : A → Set ℝ) : Prop where
  sub : ∀ i ∈ s, J i ⊆ U
  locate : ∀ x ∈ U, ∃ i ∈ s, ∀ j ∈ s, i = j ↔ x ∈ J j

private theorem subdivide {A : Type} (s : Finset A) (d : A → ℝ) (hd : ∀ i, 0 < d i) (a : ℝ) :
    ∃ b : A → ℝ, Tiles s (Ico a (a + ∑ i ∈ s, d i)) (fun i => Ico (b i) (b i + d i)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => a, ?_, ?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    let c := a + ∑ j ∈ s, d j
    have h₁ : a ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hd j).le)
    have h₂ : c ≤ c + d i := le_add_of_nonneg_right (hd i).le
    rw [Finset.sum_insert hi, add_comm (d i), ← add_assoc, ← Ico_union_Ico_eq_Ico h₁ h₂]
    let B := Function.update b i c
    have e : B i = c := Function.update_self ..
    have e' (j) (hj : j ∈ s) : B j = b j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    refine ⟨B, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [e]
        exact subset_union_right
      · rw [e' j hj]
        exact (hb.sub j hj).trans subset_union_left
    · rintro x (hx | hx)
      · obtain ⟨j,hj,h⟩ := hb.locate x hx
        refine ⟨j, Finset.mem_insert_of_mem hj, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [e]
          exact iff_of_false (ne_of_mem_of_not_mem hj hi) (fun h' => hx.2.not_ge h'.1)
        · rw [e' k hk]
          exact h k hk
      · refine ⟨i, Finset.mem_insert_self .., fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [e]
          exact iff_of_true rfl hx
        · rw [e' k hk]
          exact iff_of_false (ne_of_mem_of_not_mem hk hi).symm
            (fun h' => (hb.sub k hk h').2.not_ge hx.1)

private theorem refine_tiles {A B : Type} [Fintype A] [Fintype B]
    {U : Set ℝ} {J : A → Set ℝ} {K : B → Set ℝ} (p : B → A)
    (h : Tiles Finset.univ U J)
    (g : ∀ t, Tiles (Finset.univ.filter fun u => p u = t) (J t) K) :
    Tiles Finset.univ U K := by
  have sub (u : B) : K u ⊆ J (p u) := (g (p u)).sub u (by simp)
  refine ⟨fun u _ => (sub u).trans (h.sub (p u) (Finset.mem_univ _)), ?_⟩
  intro x hx
  obtain ⟨t,_,ht⟩ := h.locate x hx
  obtain ⟨u,hum,hu⟩ := (g t).locate x ((ht t (Finset.mem_univ _)).mp rfl)
  refine ⟨u, Finset.mem_univ _, fun v _ => ?_⟩
  by_cases hv : p v = t
  · exact hu v (by simp [hv])
  · exact iff_of_false (fun e => hv (e ▸ (Finset.mem_filter.mp hum).2))
      (fun hv' => hv ((ht _ (Finset.mem_univ _)).mpr (sub v hv')).symm)

variable {X : ℕ → Type} [∀ n, Fintype (X n)] (π : ∀ n, X (n+1) → X n)
    (m : ∀ n, X n → ℝ) (hpos : ∀ n t, 0 < m n t) (ht : ∀ n, ∑ t, m n t = 1)
    (hc : ∀ n t, (∑ u with π n u = t, m (n+1) u) = m n t)

include hpos ht hc in
private theorem nested_intervals :
    ∃ J : ∀ n, X n → Set ℝ,
      (∀ n, Tiles Finset.univ (Ico 0 1) (J n)) ∧
      (∀ n u, J (n+1) u ⊆ J n (π n u)) ∧
      (∀ n t, MeasurableSet (J n t)) ∧
      (∀ n t, volume (J n t) = ENNReal.ofReal (m n t)) := by
  obtain ⟨b₀,h₀⟩ := subdivide Finset.univ (m 0) (hpos 0) 0
  rw [ht, zero_add] at h₀
  choose c h using fun n t a =>
    subdivide (Finset.univ.filter fun u => π n u = t) (m (n+1)) (hpos (n+1)) a
  let b : ∀ n, X n → ℝ := Nat.rec (motive := fun n => X n → ℝ) b₀
    (fun n prev u => c n (π n u) (prev (π n u)) u)
  let J : ∀ n, X n → Set ℝ := fun n t => Ico (b n t) (b n t + m n t)
  have hg (n) (t : X n) :
      Tiles (Finset.univ.filter fun u => π n u = t) (J n t) (J (n+1)) := by
    have g := h n t (b n t)
    rw [hc] at g
    have eq (u) (hu : u ∈ Finset.univ.filter fun u => π n u = t) :
        b (n+1) u = c n t (b n t) u := by
      rw [← (Finset.mem_filter.mp hu).2]
    constructor
    · intro u hu
      unfold J
      rw [eq u hu]
      exact g.sub u hu
    · intro x hx
      obtain ⟨u,hu,hu'⟩ := g.locate x hx
      refine ⟨u,hu,fun v hv => ?_⟩
      unfold J
      rw [eq v hv]
      exact hu' v hv
  refine ⟨J, ?_, fun n u => (hg n (π n u)).sub u (by simp), fun _ _ => measurableSet_Ico, ?_⟩
  · intro n
    induction n with
    | zero => exact h₀
    | succ n ih => exact refine_tiles (π n) ih (hg n)
  · intro n t
    simp [J]

include hpos ht hc in
/-- Consistent positive masses of total one on the finite levels are the
cylinder probabilities of a probability measure on infinite paths. -/
theorem exists_measure :
    ∃ μ : Measure (Path π), IsProbabilityMeasure μ ∧
      ∀ n t, μ (cyl π n t) = ENNReal.ofReal (m n t) := by
  obtain ⟨J,hJ,hsub,hm,hvol⟩ := nested_intervals π m hpos ht hc
  let U := Ico (0 : ℝ) 1
  have hU : MeasurableSet U := measurableSet_Ico
  have locate (x : U) (n : ℕ) : ∃ t : X n, ∀ u, t = u ↔ x.val ∈ J n u := by
    obtain ⟨t,_,h⟩ := (hJ n).locate x.val x.property
    exact ⟨t,fun u => h u (Finset.mem_univ _)⟩
  choose node hnode using locate
  let path : U → Path π := fun x => ⟨node x, fun n =>
    ((hnode x n _).mpr (hsub n _ ((hnode x (n+1) _).mp rfl))).symm⟩
  have hp (n t) : path ⁻¹' cyl π n t = Subtype.val ⁻¹' J n t :=
    Set.ext fun x => hnode x n t
  have hpath : Measurable path := by
    apply measurable_path π
    intro n t
    change MeasurableSet (path ⁻¹' cyl π n t)
    rw [hp]
    exact measurable_subtype_coe (hm n t)
  let ν : Measure U := Measure.comap Subtype.val volume
  have hv (s : Set U) : ν s = volume (Subtype.val '' s) :=
    (MeasurableEmbedding.subtype_coe hU).comap_apply _ _
  refine ⟨ν.map path, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply hpath MeasurableSet.univ, preimage_univ, hv, image_univ,
      Subtype.range_coe]
    simp [U]
  · intro n t
    have h : J n t ⊆ range (Subtype.val : U → ℝ) := by
      rw [Subtype.range_coe]
      exact (hJ n).sub t (Finset.mem_univ _)
    rw [Measure.map_apply hpath (measurable_cyl π n t), hp, hv,
      image_preimage_eq_of_subset h, hvol]

end «GL».Tree
