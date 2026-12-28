import Compress
import ShortProjection

open Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Equi.ShortProjection

def plane (d x : ℂ) : Plane := (transverse d x, (x / d).re)

lemma plane_inj {d : ℂ} (hd : d ≠ 0) : Function.Injective (plane d) := by
  intro x y eq
  exact (div_left_inj' hd).mp (Complex.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))

lemma convert_hits {d : ℂ} (hd : d ≠ 0) (A B C : Finset ℂ) :
    (triples A B C).card ≤
    (hits (A.image (plane d)) (B.image (plane d)) (C.image (plane (-d)))).card := by
  apply card_le_card_of_injOn (fun p : Pair => (plane d p.1,plane d p.2))
  · intro p hp
    obtain ⟨h,c⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b⟩,
      mem_image.mpr ⟨_,c,?_⟩⟩
    simp [plane,transverse,add_div,Prod.mk_add_mk,add_comm]
  · exact fun _ _ _ _ h => Prod.ext (plane_inj hd (congrArg Prod.fst h))
      (plane_inj hd (congrArg Prod.snd h))

lemma columns {X Y : Finset ℂ} (sub : Y ⊆ X) (d : ℂ) :
    ((Y.image (plane d)).image Prod.fst).card ≤ (X.image (transverse d)).card := by
  rw [image_image]
  exact card_le_card (image_mono (transverse d) sub)

lemma neg_columns (X : Finset ℂ) (d : ℂ) :
    (X.image (transverse (-d))).card ≤ (X.image (transverse d)).card := by
  have eq : X.image (transverse (-d)) = (X.image (transverse d)).image Neg.neg := by
    rw [image_image]
    exact image_congr (by intro x _; simp [transverse,div_neg])
  rw [eq]
  exact card_image_le

lemma line {d : ℂ} (hd : d ≠ 0) (r : ℝ) :
    ∃ L : Pair, L.1 ≠ 0 ∧ ∀ z, transverse d z = r → Sq.lies L z := by
  have hc : conj d ≠ 0 := (map_ne_zero _).mpr hd
  refine ⟨(d / conj d, d * (2 * (r:ℂ) * Complex.I)),div_ne_zero hd hc,?_⟩
  intro z h
  have eq : z/d - conj (z/d) = 2 * (r:ℂ) * Complex.I := by
    unfold transverse at h
    rw [Complex.sub_conj,h,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change z = d / conj d * conj z + d * (2 * (r:ℂ) * Complex.I)
  rw [← eq,map_div₀]
  field_simp
  ring

lemma rows {X Y : Finset ℂ} {d : ℂ} (hd : d ≠ 0)
    (sub : Y ⊆ X) (r : ℝ) :
    ∃ L : Pair, L.1 ≠ 0 ∧ (fiber (Y.image (plane d)) r).card ≤ Sq.cap X L := by
  obtain ⟨L,nz,cover⟩ := line hd r
  refine ⟨L,nz,?_⟩
  have le : (Y.image (plane d)).filter (fun p => p.1 = r) ⊆
      (X.filter (Sq.lies L)).image (plane d) := by
    intro p hp
    obtain ⟨a,h⟩ := mem_filter.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨sub hz,cover z h⟩,rfl⟩
  exact card_image_le.trans ((card_le_card le).trans card_image_le)

end Equi.ShortProjection
