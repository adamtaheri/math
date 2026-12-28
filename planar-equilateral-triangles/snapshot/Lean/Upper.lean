import Greedy
open Finset Complex Filter
open scoped ComplexConjugate
noncomputable section
namespace Sq

def Sparse (A : Finset ℂ) (m : ℝ) :=
  ∀ L : Pair, L.1 ≠ 0 → (cap A L:ℝ) ≤ m

theorem sparse_scale {A : Finset ℂ} {m : ℝ} (h : Sparse A m) {z : ℂ}
    (hz : z ≠ 0) : Sparse (A.image (z*·)) m := by
  intro L hn
  let M : Pair := (L.1 * conj z / z,L.2 / z)
  have hM : M.1 ≠ 0 := div_ne_zero (mul_ne_zero hn ((map_ne_zero_iff _ (by exact
    (starRingEnd ℂ).injective)).mpr hz)) hz
  have hs : (A.image (z*·)).filter (lies L) ⊆ (A.filter (lies M)).image (z*·) := by
    intro b hb
    obtain ⟨hh,t⟩ := mem_filter.mp hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    refine mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,?_⟩, rfl⟩
    unfold lies at *
    rw [map_mul] at t
    simp only [M]
    field_simp
    linear_combination t
  refine le_trans ?_ (h M hM)
  exact_mod_cast ((card_le_card hs).trans card_image_le)

end Sq
