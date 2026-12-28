module
public import Letac.FirstExclude
public import Letac.BinaryNear
public import Letac.BinaryExclude
public import Letac.Polynomial
public import Letac.Isolate
import Letac.First

/-!
One light label is impossible. No bound on the number, spacing or
weights of the labels on the other die is needed.
-/
public section
noncomputable section
namespace Letac
open Finset Polynomial
variable {A B : Die}

/-- No positive pair with a binary normalized product has exactly one
nonmaximal coefficient on the first side. -/
theorem Flat.no_one_light (h : Flat A B) : ¬ A.oneLight := by
  intro hl
  obtain ⟨ds,⟨hlen,hc,-,hp⟩,-⟩ := h.factor_maxima hl
  match ds with
  | [] => simp at hlen
  | [_] => simp at hlen
  | d::e::ds =>
    have htwo := h.first_two hl hc hp
    obtain ⟨W,hr,ht,ha,hn,he⟩ := h.near_partner hl hc hp
    exact W.binary_exclude hc htwo hr ht ha hn he

/-- An isolated part of either die in a counterexample must itself have
at least two distinct labels of strictly less than maximum weight. -/
theorem Flat.two_lighter_in_part (h : Flat A B) (hf : ¬ (A.Fair ∧ B.Fair))
    (I : Finset ℤ) (hne : I.Nonempty) (hi : I ⊆ A.s) (his : Isolated A B I) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ i ∉ A.maxima ∧ j ∉ A.maxima := by
  let P := A.part I hne hi
  have hp : Flat P B := h.part I hne hi his
  have hbad : ¬ (P.Fair ∧ B.Fair) := by
    intro e
    obtain ⟨_,_,j,hj,_,_,hj',-⟩ := h.first hf
    rw [Die.x,e.2 _ hj _ B.base_mem,div_self (B.pos _ B.base_mem).ne'] at hj'
    exact lt_irrefl _ hj'
  obtain ⟨i,hI,_,_,_,hix,-⟩ := hp.first hbad
  have hn : i ∉ P.maxima := by
    rw [hp.maxima_eq]
    intro him
    exact hix.ne (Die.mem_units.mp him).2
  have hother : ∃ j ∈ P.s, j ∉ P.maxima ∧ j ≠ i := by
    by_contra! hno
    exact hp.no_one_light ⟨i,⟨hI,hn⟩,fun j hj => hno j hj.1 hj.2⟩
  obtain ⟨j,hJ,hjn,hne'⟩ := hother
  have eq : P.maxima = I ∩ A.maxima := h.part_maxima I hne hi his
  rw [eq] at hn hjn
  exact ⟨i,hI,j,hJ,hne'.symm,fun h => hn (mem_inter.mpr ⟨hI,h⟩),
    fun h => hjn (mem_inter.mpr ⟨hJ,h⟩)⟩

theorem Flat.two_lighter (h : Flat A B) (hf : ¬ (A.Fair ∧ B.Fair)) :
    ∃ i ∈ A.s, ∃ j ∈ A.s, i ≠ j ∧ i ∉ A.maxima ∧ j ∉ A.maxima :=
  h.two_lighter_in_part hf A.s A.ne (by exact fun _ ha => ha)
    (fun _ _ _ _ _ hk _ _ _ => hk)

/-- The first law may have at most one exceptional label. It then has
none, and the second law must be uniform too. -/
theorem Flat.fair_of_at_most_one (h : Flat A B)
    (hx : ∀ i ∈ A.s, ∀ j ∈ A.s, i ∉ A.maxima → j ∉ A.maxima → i = j) :
    A.Fair ∧ B.Fair := by
  by_contra hn
  obtain ⟨i,hi,j,hj,hne,hi',hj'⟩ := h.two_lighter hn
  exact hne (hx _ hi _ hj hi' hj')

namespace FinitePMF
variable {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}

theorem Independent.no_one_light (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint)) : ¬ P.toDie.oneLight :=
  (h.uniformSum_iff_flat.mp hu).no_one_light

theorem Independent.uniform_of_at_most_one (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (hx : ∀ i ∈ P.support, ∀ j ∈ P.support,
      i ∉ P.toDie.maxima → j ∉ P.toDie.maxima → i = j) :
    UniformOn P.support P.prob ∧ UniformOn Q.support Q.prob := by
  rw [P.uniform_iff_fair,Q.uniform_iff_fair]
  exact (h.uniformSum_iff_flat.mp hu).fair_of_at_most_one hx
end FinitePMF

/-- Polynomial form, allowing any nonempty finite set of unit coefficients. -/
theorem one_light_obstruction (U : Finset ℕ) (hu : U.Nonempty) (t : ℕ) (ht : t ∉ U)
    (a : ℝ) (ha : 0 < a) (hs : a < 1) (B : ℝ[X]) (hne : B ≠ 0)
    (hpos : ∀ n, 0 ≤ B.coeff n) :
    ∃ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n ∉ ({0,1} : Set ℝ) := by
  by_contra! h
  exact (Companion.flat_of_binary B hne hpos U t a ha ht h).no_one_light
    (Companion.light U t a ha hs ht hu).1

end Letac
