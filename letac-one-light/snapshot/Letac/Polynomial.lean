module
public import Letac.Main
public import Mathlib.Algebra.Polynomial.Coeff

/-!
The prime-count result in the original polynomial language.
The companion may have any finite degree and may vanish at zero.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset Polynomial

namespace Companion
variable (B : ℝ[X]) (hne : B ≠ 0) (hpos : ∀ n, 0 ≤ B.coeff n)

def die (B : ℝ[X]) (hne : B ≠ 0) (hpos : ∀ n, 0 ≤ B.coeff n) : Die where
  s := B.support.image ((↑) : ℕ → ℤ)
  ne := (support_nonempty.mpr hne).image _
  w := fun j => B.coeff j.toNat
  pos := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    simpa using lt_of_le_of_ne (hpos k) (mem_support_iff.mp hk).symm

theorem row (i n : ℕ) (v : ℝ) :
    (∑ j ∈ (die B hne hpos).s, if (i:ℤ)+j = n then v*(die B hne hpos).w j else 0) =
    v*(X^i*B).coeff n := by
  simp only [die, sum_image (Nat.cast_injective (R:=ℤ)).injOn, Int.toNat_natCast,
    coeff_X_pow_mul']
  by_cases h : i ≤ n
  · rw [ite_eq_left h, sum_eq_single (n-i)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hj
      have hz : B.coeff (n-i) = 0 := by simpa [mem_support_iff] using hj
      simp [hz]
  · rw [ite_eq_right h,mul_zero]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)

variable (U : Finset ℕ) (t : ℕ) (a : ℝ)
def left (U : Finset ℕ) (t : ℕ) (a : ℝ) (ha : 0 < a) : Die where
  s := insert (t:ℤ) (U.image ((↑) : ℕ → ℤ))
  ne := ⟨t, mem_insert_self ..⟩
  w := fun i => if i = t then a else 1
  pos := by intro i _; split <;> positivity

theorem convert (ha : 0 < a) (ht : t ∉ U) (n : ℕ) :
    mass (left U t a ha) (die B hne hpos) n =
      (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n := by
  have hx : (t:ℤ) ∉ U.image ((↑) : ℕ → ℤ) := by simpa using ht
  rw [mass,fiber,sum_filter,sum_product,add_mul,mul_assoc,coeff_add,coeff_C_mul,add_comm]
  change (∑ i ∈ insert (t:ℤ) (U.image ((↑) : ℕ → ℤ)), _) = _
  rw [sum_insert hx,sum_image (Nat.cast_injective (R:=ℤ)).injOn, sum_mul]
  congr 1
  · simpa [left] using row B hne hpos t n a
  · change _ = lcoeff ℝ n _
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    have hne' : i ≠ t := fun h => ht (h ▸ hi)
    simpa [left,hne'] using row B hne hpos i n 1

theorem maxima (ha : 0 < a) (hs : a < 1) (ht : t ∉ U) (hu : U.Nonempty) :
    (left U t a ha).maxima = U.image ((↑) : ℕ → ℤ) := by
  let S := U.image ((↑) : ℕ → ℤ)
  have ht' : (t:ℤ) ∉ S := by simpa [S] using ht
  ext i
  rw [Die.maxima,mem_filter]
  change i ∈ insert (t:ℤ) S ∧ _ ↔ _
  have hw (j : ℤ) (hj : j ∈ S) : (left U t a ha).w j = 1 := by
    have h : j ≠ t := fun he => ht' (he ▸ hj)
    simp [left,h]
  constructor
  · rintro ⟨hi,h⟩
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨j,hj⟩ := hu.image ((↑) : ℕ → ℤ)
      have he := h j (mem_insert_of_mem hj)
      rw [hw j hj] at he
      simp [left,hs.not_ge] at he
    · exact hi
  · intro hi
    refine ⟨mem_insert_of_mem hi,fun j _ => ?_⟩
    rw [hw i hi]
    simp only [left]
    split <;> first | exact hs.le | exact le_rfl

theorem light (ha : 0 < a) (hs : a < 1) (ht : t ∉ U) (hu : U.Nonempty) :
    (left U t a ha).oneLight ∧ (left U t a ha).maxima.card = U.card := by
  have hmax := maxima U t a ha hs ht hu
  have ht' : (t:ℤ) ∉ U.image ((↑) : ℕ → ℤ) := by simpa using ht
  rw [Die.oneLight,hmax]
  refine ⟨⟨(t:ℤ),⟨mem_insert_self ..,ht'⟩,?_⟩,card_image_of_injective U Nat.cast_injective⟩
  intro i hi
  exact (mem_insert.mp hi.1).resolve_right hi.2

theorem left_nonneg (ha : 0 < a) {i : ℤ} (hi : i ∈ (left U t a ha).s) : 0 ≤ i := by
  rcases mem_insert.mp hi with h|h
  · omega
  · obtain ⟨k,_,rfl⟩ := mem_image.mp h
    omega

theorem flat_of_binary (ha : 0 < a) (ht : t ∉ U)
    (h : ∀ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n ∈ ({0,1} : Set ℝ)) :
    Flat (left U t a ha) (die B hne hpos) := by
  refine ⟨1,?_⟩
  intro i hi j hj
  have hi' := left_nonneg U t a ha hi
  have hj' : 0 ≤ j := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    omega
  have hm := h (i+j).toNat
  rw [←Companion.convert B hne hpos U t a ha ht,Int.toNat_of_nonneg (by omega)] at hm
  have hx : 0 < mass (left U t a ha) (die B hne hpos) (i+j) := by
    apply sum_pos
    · intro z hz
      obtain ⟨hz1,hz2,-⟩ := (mem_fiber _ _).mp hz
      exact mul_pos ((left U t a ha).pos _ hz1) ((die B hne hpos).pos _ hz2)
    · exact ⟨(i,j),(mem_fiber _ _).mpr ⟨hi,hj,rfl⟩⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  exact hm.resolve_left hx.ne'

end Companion
open Companion

/-- An ordinary real polynomial with a prime number of unit coefficients,
one strictly lighter coefficient and no others has no nonzero nonnegative
multiplier giving a binary product. -/
theorem prime_obstruction (U : Finset ℕ) (hp : U.card.Prime) (t : ℕ) (ht : t ∉ U)
    (a : ℝ) (ha : 0 < a) (hs : a < 1) (B : ℝ[X]) (hne : B ≠ 0) (hpos : ∀ n, 0 ≤ B.coeff n) :
    ∃ n : ℕ, (((∑ i ∈ U, X^i) + C a*X^t)*B).coeff n ∉ ({0,1} : Set ℝ) := by
  by_contra! h
  have hu := card_pos.mp hp.pos
  obtain ⟨hl,hc⟩ := light U t a ha hs ht hu
  have hf := flat_of_binary B hne hpos U t a ha ht h
  exact hf.no_prime_maxima hl (hc.symm ▸ hp)

end Letac
