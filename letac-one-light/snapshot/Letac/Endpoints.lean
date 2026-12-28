module
public import Letac.Basic

/-!
The largest sum has one representation. Its mass forces both final
weights to equal the corresponding initial weights. Swapping the dice
preserves every fibre size and every mass.

The final section relates positive weights to independent, finitely
supported probability mass functions on the integers.
-/

@[expose] public section
noncomputable section
namespace Letac
open Finset

def Die.last (A : Die) := A.s.max' A.ne

theorem Die.last_mem (A : Die) : A.last ∈ A.s := max'_mem _ _

theorem Die.label_le (A : Die) {j : ℤ} (hj : j ∈ A.s) : j ≤ A.last :=
  le_max' _ _ hj

variable {A B : Die}

theorem fiber_last (A B : Die) : fiber A B (A.last + B.last) = {(A.last, B.last)} := by
  ext ⟨i,j⟩
  rw [mem_fiber, mem_singleton]
  constructor
  · rintro ⟨hi,hj,he⟩
    have := A.label_le hi
    have := B.label_le hj
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rintro h
    cases h
    exact ⟨A.last_mem,B.last_mem,rfl⟩

theorem UnitFlat.last_mul (h : UnitFlat A B) : A.x A.last * B.x B.last = 1 := by
  simpa only [fiber_last, sum_singleton] using h A.last A.last_mem B.last B.last_mem

theorem UnitFlat.last_left (h : UnitFlat A B) : A.x A.last = 1 := by
  refine le_antisymm (h.left_le A.last_mem) ?_
  rw [← h.last_mul]
  exact mul_le_of_le_one_right (A.x_pos A.last_mem).le (h.right_le B.last_mem)

theorem UnitFlat.last_right (h : UnitFlat A B) : B.x B.last = 1 := by
  simpa only [h.last_left, one_mul] using h.last_mul

theorem mem_fiber_swap (A B : Die) (n : ℤ) (t : ℤ × ℤ) :
    t ∈ fiber A B n ↔ t.swap ∈ fiber B A n := by
  rcases t with ⟨i,j⟩
  simp only [Prod.swap_prod_mk, mem_fiber, add_comm j i, and_left_comm]

theorem fiber_swap (A B : Die) (n : ℤ) :
    (fiber A B n).card = (fiber B A n).card :=
  card_equiv (Equiv.prodComm ℤ ℤ) (mem_fiber_swap A B n)

theorem mass_swap (A B : Die) (n : ℤ) : mass A B n = mass B A n :=
  sum_equiv (Equiv.prodComm ℤ ℤ) (mem_fiber_swap A B n) (fun _ _ => mul_comm _ _)

theorem Flat.swap (h : Flat A B) : Flat B A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun j hj i hi => ?_⟩
  rw [mass_swap, add_comm j i, hc i hi j hj]

/-! ## Independent finite probability laws -/

/-- A finitely supported probability mass function on the integers,
with the support specified exactly. -/
structure FinitePMF where
  support : Finset ℤ
  prob : ℤ → ℝ
  pos : ∀ i ∈ support, 0 < prob i
  outside : ∀ i ∉ support, prob i = 0
  total : ∑ i ∈ support, prob i = 1

namespace FinitePMF

variable (P Q : FinitePMF) (joint : ℤ → ℤ → ℝ)

theorem nonempty : P.support.Nonempty := by
  by_contra h
  have ht := P.total
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
  exact zero_ne_one ht

def toDie : Die := ⟨P.support, P.nonempty, P.prob, P.pos⟩

/-- Uniform mass on the indicated finite set, zero everywhere else. -/
def UniformOn (s : Finset ℤ) (p : ℤ → ℝ) :=
  ∀ i, p i = if i ∈ s then 1 / (s.card : ℝ) else 0

def Independent := ∀ i j, joint i j = P.prob i * Q.prob j

def attainable := (P.support ×ˢ Q.support).image (fun t => t.1 + t.2)

/-- Probability of the event that the two coordinates sum to `n`.
Under independence all mass is on the indicated rectangle. -/
def sumProb (n : ℤ) :=
  ∑ t ∈ P.support ×ˢ Q.support, if t.1 + t.2 = n then joint t.1 t.2 else 0

theorem mem_attainable {i j : ℤ} (hi : i ∈ P.support) (hj : j ∈ Q.support) :
    i + j ∈ P.attainable Q :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

variable {P Q joint}

theorem Independent.sumProb_eq_mass (h : P.Independent Q joint) (n : ℤ) :
    P.sumProb Q joint n = mass P.toDie Q.toDie n := by
  unfold Independent at h
  simp only [sumProb, mass, fiber, toDie, sum_filter, h]

private theorem uniform_iff_constant {s : Finset ℤ} {p : ℤ → ℝ}
    (hs : s.Nonempty) (ht : ∑ i ∈ s, p i = 1) (hz : ∀ i ∉ s, p i = 0) :
    UniformOn s p ↔ ∃ c, ∀ i ∈ s, p i = c := by
  constructor
  · intro h
    exact ⟨_,fun i hi => (h i).trans (ite_eq_left hi)⟩
  · rintro ⟨c,hc⟩ i
    split
    · rename_i hi
      rw [hc i hi, eq_div_iff (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hs)), mul_comm]
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul] at ht
      exact ht
    · exact hz i ‹_›

theorem uniform_iff_fair (P : FinitePMF) :
    UniformOn P.support P.prob ↔ P.toDie.Fair := by
  rw [uniform_iff_constant P.nonempty P.total P.outside]
  constructor
  · rintro ⟨_,hc⟩ i hi j hj
    exact (hc i hi).trans (hc j hj).symm
  · intro h
    obtain ⟨j,hj⟩ := P.nonempty
    exact ⟨P.prob j, fun i hi => h i hi j hj⟩

theorem Independent.sumProb_total (h : P.Independent Q joint) :
    ∑ n ∈ P.attainable Q, P.sumProb Q joint n = 1 := by
  have hm : ∀ t ∈ P.support ×ˢ Q.support, t.1 + t.2 ∈ P.attainable Q :=
    fun t ht => mem_image_of_mem (fun u : ℤ × ℤ => u.1 + u.2) ht
  simp only [h.sumProb_eq_mass, mass, fiber, toDie]
  rw [sum_fiberwise_of_maps_to (g := fun t : ℤ × ℤ => t.1 + t.2) hm,
    sum_product, ← sum_mul_sum, P.total, Q.total, one_mul]

theorem sumProb_outside (P Q : FinitePMF) (joint : ℤ → ℤ → ℝ) :
    ∀ n ∉ P.attainable Q, P.sumProb Q joint n = 0 := by
  intro n hn
  apply sum_eq_zero
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj⟩ := mem_product.mp ht
  exact ite_eq_right (fun he : i + j = n => hn (he ▸ P.mem_attainable Q hi hj))

/-- The sumset is precisely the positive support of the sum law. -/
theorem Independent.sumProb_pos_iff (h : P.Independent Q joint) (n : ℤ) :
    0 < P.sumProb Q joint n ↔ n ∈ P.attainable Q := by
  constructor
  · intro hp
    by_contra hn
    exact hp.ne' (P.sumProb_outside Q joint n hn)
  · intro hn
    obtain ⟨⟨i,j⟩,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    rw [h.sumProb_eq_mass]
    apply sum_pos
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb,-⟩ := (mem_fiber P.toDie Q.toDie).mp hab
      exact mul_pos (P.pos a ha) (Q.pos b hb)
    · exact ⟨(i,j),(mem_fiber P.toDie Q.toDie).mpr ⟨hi,hj,rfl⟩⟩

/-- Uniformity on the actual sumset is exactly flatness for the
associated weighted dice when the draws are independent. -/
theorem Independent.uniformSum_iff_flat (h : P.Independent Q joint) :
    UniformOn (P.attainable Q) (P.sumProb Q joint) ↔ Flat P.toDie Q.toDie := by
  have hs : (P.attainable Q).Nonempty :=
    image_nonempty.mpr (P.nonempty.product Q.nonempty)
  rw [uniform_iff_constant hs h.sumProb_total (P.sumProb_outside Q joint)]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun i hi j hj => ?_⟩
    rw [← h.sumProb_eq_mass, hc _ (P.mem_attainable Q hi hj)]
  · rintro ⟨c,hc⟩
    refine ⟨c,fun n hn => ?_⟩
    obtain ⟨⟨i,j⟩,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hj⟩ := mem_product.mp ht
    rw [h.sumProb_eq_mass]
    exact hc i hi j hj

end FinitePMF

/-! ## Normalizing an arbitrary weighted die -/

def Die.total (A : Die) := ∑ i ∈ A.s, A.w i

theorem Die.total_pos (A : Die) : 0 < A.total := sum_pos A.pos A.ne

def Die.toPMF (A : Die) : FinitePMF where
  support := A.s
  prob i := if i ∈ A.s then A.w i / A.total else 0
  pos i hi := by rw [ite_eq_left hi]; exact div_pos (A.pos i hi) A.total_pos
  outside _ hi := ite_eq_right hi
  total := by
    calc
      _ = ∑ i ∈ A.s, A.w i / A.total := sum_congr rfl (fun _ hi => ite_eq_left hi)
      _ = 1 := by rw [← sum_div]; exact div_self A.total_pos.ne'

theorem Die.toPMF_prob (A : Die) {i : ℤ} (hi : i ∈ A.s) :
    A.toPMF.toDie.w i = A.w i / A.total := ite_eq_left hi

theorem Die.toPMF_fair_iff (A : Die) : A.toPMF.toDie.Fair ↔ A.Fair := by
  change (∀ i ∈ A.s, ∀ j ∈ A.s, A.toPMF.toDie.w i = A.toPMF.toDie.w j) ↔ A.Fair
  unfold Fair
  simp (config := { contextual := true }) only [A.toPMF_prob, div_left_inj₀ A.total_pos.ne']

theorem mass_toPMF (A B : Die) (n : ℤ) :
    mass A.toPMF.toDie B.toPMF.toDie n = mass A B n / (A.total * B.total) := by
  unfold mass
  rw [sum_div]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj,-⟩ := (mem_fiber A B).mp ht
  exact (congrArg₂ (· * ·) (A.toPMF_prob hi) (B.toPMF_prob hj)).trans (div_mul_div_comm ..)

theorem Flat.toPMF (h : Flat A B) : Flat A.toPMF.toDie B.toPMF.toDie := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c / (A.total * B.total),fun i hi j hj => ?_⟩
  rw [mass_toPMF, hc i hi j hj]

open FinitePMF in
/-- The formulation using positive weights is equivalent to the question
for independent, finitely supported probability laws. -/
theorem question_iff_finitePMF :
    Question ↔ ∀ (P Q : FinitePMF) (joint : ℤ → ℤ → ℝ), Independent P Q joint →
      UniformOn (attainable P Q) (sumProb P Q joint) →
      UniformOn P.support P.prob ∧ UniformOn Q.support Q.prob := by
  constructor
  · intro h P Q joint hInd hu
    rw [P.uniform_iff_fair, Q.uniform_iff_fair]
    exact h _ _ (hInd.uniformSum_iff_flat.mp hu)
  · intro h A B hf
    let joint := fun i j => A.toPMF.prob i * B.toPMF.prob j
    have hInd : Independent A.toPMF B.toPMF joint := fun _ _ => rfl
    have hu := h _ _ joint hInd (hInd.uniformSum_iff_flat.mpr hf.toPMF)
    rwa [uniform_iff_fair, uniform_iff_fair, A.toPMF_fair_iff, B.toPMF_fair_iff] at hu

end Letac
