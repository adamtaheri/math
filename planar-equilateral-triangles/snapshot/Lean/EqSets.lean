import EqCore
open Finset Complex
noncomputable section
namespace Equi
open scoped Classical

def equalSides (X : Finset ℂ) : Prop :=
  ∃ a b c : ℂ, X = {a,b,c} ∧ dist a b = dist a c ∧ dist b c = dist a c
def triangles (P : Finset ℂ) := (P.powersetCard 3).filter equalSides

lemma solve {w : ℂ} (h : ‖w‖ = 1) (g : ‖w-1‖ = 1) : w = v ∨ w = u := by
  have t := normSq_eq_norm_sq w
  have s := normSq_eq_norm_sq (w-1)
  rw [normSq_apply,h] at t
  rw [normSq_apply,g] at s
  simp only [sub_re,sub_im,one_re,one_im,sub_zero] at s
  have a : w.re = 1/2 := by linarith
  rw [a] at t
  have b : (w.im-Real.sqrt 3/2)*(w.im-(-Real.sqrt 3/2))=0 := by nlinarith [sq]
  rcases mul_eq_zero.mp b with r|r
  · exact Or.inl (Complex.ext a (sub_eq_zero.mp r))
  · exact Or.inr (Complex.ext a (sub_eq_zero.mp r))

lemma orientation {a b c : ℂ} (hn : a ≠ c)
    (h : dist a b = dist a c) (g : dist b c = dist a c) :
    b = mid a c ∨ b = mid c a := by
  have nz := sub_ne_zero.mpr hn.symm
  rw [dist_comm a b,dist_comm a c,dist_eq_norm,dist_eq_norm] at h
  rw [dist_comm a c,dist_eq_norm,dist_eq_norm] at g
  have ne := norm_ne_zero_iff.mpr nz
  have t : ‖(b-a)/(c-a)‖ = 1 := by rw [norm_div,h,div_self ne]
  have s : ‖(b-a)/(c-a)-1‖ = 1 := by
    rw [div_sub_one nz,sub_sub_sub_cancel_right,norm_div,g,div_self ne]
  rcases solve t s with hh | hh
  · left
    unfold mid
    linear_combination (div_eq_iff nz).mp hh - a*uv
  · right
    unfold mid
    linear_combination (div_eq_iff nz).mp hh - a*uv

def vertices (p : Pair) : Finset ℂ := {p.1,(rot p).1,p.2}
lemma verts_rot (p : Pair) : vertices (rot p) = vertices p := by
  unfold vertices
  rw [r2]
  ext x
  simp only [mem_insert,mem_singleton,rot]
  tauto

lemma lift {P X : Finset ℂ} (hx : X ∈ triangles P) :
    ∃ p ∈ counted P, vertices p = X := by
  obtain ⟨hc,a,b,c,rfl,h,g⟩ := mem_filter.mp hx
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hc
  have hn : a ≠ c := by
    intro he
    subst c
    have t : ({a,b,a} : Finset ℂ) = {a,b} := by ext; simp; tauto
    rw [t] at size
    have tt := card_insert_le a ({b} : Finset ℂ)
    rw [card_singleton] at tt
    omega
  rcases orientation hn h g with t|t
  · subst b
    exact ⟨(a,c),mem.mpr ⟨sub (by simp),sub (by simp),sub (by simp [rot])⟩,rfl⟩
  · subst b
    refine ⟨(c,a),mem.mpr ⟨sub (by simp),sub (by simp),sub (by simp [rot])⟩,?_⟩
    ext
    simp only [vertices,rot,mem_insert,mem_singleton]
    tauto

theorem unorderedBound (P : Finset ℂ) : 3 * (triangles P).card ≤ (counted P).card := by
  have h (X : Finset ℂ) (hx : X ∈ triangles P) :
      3 ≤ ((counted P).filter fun p => vertices p = X).card := by
    obtain ⟨p,hp,rfl⟩ := lift hx
    have sub : vertices p ⊆ (((counted P).filter fun q => vertices q = vertices p).image Prod.fst) := by
      intro z hz
      simp only [vertices,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      · exact mem_image.mpr ⟨rot p,mem_filter.mpr ⟨rotates hp,verts_rot p⟩,rfl⟩
      · exact mem_image.mpr ⟨rot (rot p),mem_filter.mpr ⟨rotates (rotates hp),
          (verts_rot _).trans (verts_rot p)⟩,by rw [r2]⟩
    have t := (card_le_card sub).trans card_image_le
    rw [(mem_powersetCard.mp (mem_filter.mp hx).1).2] at t
    exact t
  have t := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at t
  exact t.trans (card_filter_le _ _)
end Equi
