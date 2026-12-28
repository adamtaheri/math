import Progressions
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
open Finset
open scoped Classical Pointwise NNRat
noncomputable section
namespace Equi.ShortProjection

lemma diff_eq (X : Finset ℂ) : differences X = X-X := by
  ext x
  simp [differences,mem_sub]
  grind

lemma size {X : Finset ℂ} {K : ℕ} (nonempty : X.Nonempty)
    (small : (differences X).card ≤ K * X.card) (i : ℕ) :
    (i • X - (1:ℕ) • X).card ≤ K^(i+1) * X.card := by
  have p : 0 < (X.card : ℚ≥0) := by exact_mod_cast card_pos.mpr nonempty
  rw [diff_eq] at small
  have c : ((X-X).card : ℚ≥0) / X.card ≤ K :=
    (div_le_iff₀ p).mpr (by exact_mod_cast small)
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub nonempty X i 1
  have u := h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c (i+1)) p.le)
  exact_mod_cast u

def cutoff (K t : ℕ) := ∏ i : Fin t, K^(i.val+1)

lemma progression_in_difference {X : Finset ℂ} {K t : ℕ}
    (small : (differences X).card ≤ K * X.card) (big : cutoff K t < X.card) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i : Fin t, i.val • d ∈ X-X := by
  have pos : 0 < X.card := lt_of_le_of_lt (Nat.zero_le _) big
  let dom := X ×ˢ Fintype.piFinset (fun _ : Fin t => X)
  let box (i : Fin t) := i.val • X - (1:ℕ) • X
  let cod := Fintype.piFinset box
  let f := fun p : ℂ × (Fin t → ℂ) => fun i : Fin t => i.val • p.1 - p.2 i
  have fewer : cod.card < dom.card := by
    simp only [cod,dom,card_product,Fintype.card_piFinset]
    have u : (∏ i, (box i).card) ≤ ∏ i : Fin t, K^(i.val+1) * X.card :=
      prod_le_prod' (fun i _ => size (card_pos.mp pos) small i.val)
    rw [prod_mul_distrib] at u
    exact lt_of_le_of_lt u (Nat.mul_lt_mul_of_pos_right big (by positivity))
  have maps : Set.MapsTo f dom cod := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_sub.mpr ⟨_, nsmul_mem_nsmul a, p.2 i,
      by rw [one_smul]; exact Fintype.mem_piFinset.mp b i, rfl⟩
  obtain ⟨x,hx,y,hy,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to fewer maps
  have eq (i : Fin t) : i.val • x.1 - x.2 i = i.val • y.1 - y.2 i := congrFun same i
  refine ⟨x.1 - y.1, sub_ne_zero.mpr ?_, ?_⟩
  · intro h
    refine ne (Prod.ext h (funext fun i => ?_))
    have e := eq i
    rw [h] at e
    exact sub_right_inj.mp e
  intro i
  refine mem_sub.mpr ⟨x.2 i,Fintype.mem_piFinset.mp (mem_product.mp hx).2 i,
    y.2 i,Fintype.mem_piFinset.mp (mem_product.mp hy).2 i,?_⟩
  rw [smul_sub]
  linear_combination -(eq i)

def transverse (d x : ℂ) := (x/d).im

theorem projected {X : Finset ℂ} {K t : ℕ}
    (small : (differences X).card ≤ K * X.card) (big : cutoff K t < X.card) :
    ∃ d : ℂ, d ≠ 0 ∧ (X.image (transverse d)).card * t ≤ K^3 * X.card := by
  obtain ⟨d,hd,prog⟩ := progression_in_difference small big
  let R := X.image (transverse d)
  have pick : ∀ r ∈ R, ∃ x ∈ X, transverse d x = r := fun _ h => mem_image.mp h
  choose! g hg rg using pick
  let f (p : ℝ × Fin t) := g p.1 + p.2.val • d
  have fixed (p : ℝ × Fin t) (h : p.1 ∈ R) : transverse d (f p) = p.1 := by
    unfold transverse f
    rw [add_div,nsmul_eq_mul,mul_div_cancel_right₀ _ hd,Complex.add_im,Complex.natCast_im,add_zero]
    exact rg _ h
  have bound : (R ×ˢ (univ : Finset (Fin t))).card ≤
      ((2:ℕ) • X - (1:ℕ) • X).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp (prog p.2)
      rw [one_smul,two_smul]
      exact mem_sub.mpr ⟨g p.1+a,mem_add.mpr ⟨_,hg _ (mem_product.mp hp).1,a,ha,rfl⟩,
        b,hb,by unfold f; rw [← e]; abel⟩
    intro p hp q hq eq
    have r := (fixed p (mem_product.mp hp).1).symm.trans
      ((congrArg (transverse d) eq).trans (fixed q (mem_product.mp hq).1))
    unfold f at eq
    rw [r,add_right_inj,nsmul_eq_mul,nsmul_eq_mul] at eq
    exact Prod.ext r (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hd eq)))
  rw [card_product,card_univ,Fintype.card_fin] at bound
  exact ⟨d,hd,bound.trans (size (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)) small 2)⟩

#print axioms projected
end Equi.ShortProjection
