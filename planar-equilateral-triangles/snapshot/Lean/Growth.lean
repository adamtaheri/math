import Cells
open Finset Complex Metric MeasureTheory
open scoped Classical
noncomputable section
namespace Equi.Grid
open private unitV creates uniqueNext from Multiplicity

lemma rotatedSite {z x : ℂ} (a : lattice z) (b : lattice x) : lattice (mid z x) := by
  obtain ⟨i,j,rfl⟩ := a
  obtain ⟨k,l,rfl⟩ := b
  refine ⟨i+j-l,k+l-i,?_⟩
  unfold site mid
  push_cast
  linear_combination (-(i:ℂ)+l)*uv - j*prod - l*vsq

lemma midpointNorm (z x : ℂ) : ‖mid z x‖ = ‖x-v*z‖ := by
  rw [show mid z x = v*(x-v*z) from by unfold mid; linear_combination z*vsq,
    norm_mul,unitV,one_mul]

lemma discreteRadius {z : ℂ} (hz : lattice z) : ∃ k : ℕ, ‖z‖^2 = k := by
  obtain ⟨i,j,rfl⟩ := hz
  have eq : ‖site i j‖^2 = ((i^2+i*j+j^2:ℤ):ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,site_re,site_im,D]
    push_cast
    linear_combination (j:ℝ)^2/4 * Equi.sq
  have pos : (0:ℝ) ≤ ((i^2+i*j+j^2:ℤ):ℝ) := eq ▸ sq_nonneg _
  have h : 0 ≤ i^2+i*j+j^2 := by exact_mod_cast pos
  use (i^2+i*j+j^2).toNat
  rw [eq,←Int.cast_natCast,Int.toNat_of_nonneg h]

def initial (S : Finset ℂ) : Prop :=
    (∀ y ∈ S, lattice y) ∧
    (∀ x, lattice x → x ∉ S → ∀ y ∈ S, ‖y‖ ≤ ‖x‖)

/-- Select a nearest unoccupied lattice point. Equal radii can be broken arbitrarily. -/
theorem nextSite {S : Finset ℂ} (hs : initial S) :
    ∃ z : ℂ, lattice z ∧ z ∉ S ∧ initial (insert z S) := by
  have remain : ∃ k : ℕ, ∃ z, lattice z ∧ z ∉ S ∧ ‖z‖^2 = k := by
    have e : ∃ x : ℂ, lattice x ∧ x ∉ S := by
      by_contra! bad
      have sub : Set.range (fun j : ℤ => (j:ℂ)) ⊆ (S : Set ℂ) := by
        rintro _ ⟨j,rfl⟩
        exact bad _ ⟨j,0,by simp [site]⟩
      exact (Set.infinite_range_of_injective (fun i j h => Int.cast_injective (α:=ℂ) h :
        Function.Injective (fun j : ℤ => (j:ℂ)))) (S.finite_toSet.subset sub)
    obtain ⟨x,hx,nx⟩ := e
    obtain ⟨k,hk⟩ := discreteRadius hx
    exact ⟨k,x,hx,nx,hk⟩
  obtain ⟨z,hz,nz,e⟩ := Nat.find_spec remain
  refine ⟨z,hz,nz,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|m
    · exact hz
    · exact hs.1 _ m
  · intro x hx nx y hy
    have ns := (not_or.mp (mt mem_insert.mpr nx)).2
    rcases mem_insert.mp hy with rfl|m
    · obtain ⟨k,hk⟩ := discreteRadius hx
      have h := Nat.find_min' remain (m:=k) ⟨x,hx,ns,hk⟩
      have bound : ‖y‖^2 ≤ ‖x‖^2 := by rw [e,hk]; exact_mod_cast h
      nlinarith [norm_nonneg x]
    · exact hs.2 _ hx ns _ m

def earlier (S : Finset ℂ) (z : ℂ) :=
  S.filter fun x => ‖x‖ < ‖z‖ ∧ ‖x-v*z‖ < ‖z‖

lemma prior {S : Finset ℂ} {z x : ℂ} (hs : initial (insert z S))
    (hx : lattice x) (h : ‖x‖ < ‖z‖) : x ∈ S := by
  have mem : x ∈ insert z S := by
    by_contra n
    exact h.not_ge (hs.2 x hx n z (mem_insert_self _ _))
  exact (mem_insert.mp mem).resolve_left (fun e => h.ne (congrArg norm e))

theorem growth {S : Finset ℂ} {z : ℂ} (hs : initial (insert z S)) (nz : z ∉ S) :
    (triangles S).card + (earlier S z).card ≤ (triangles (insert z S)).card := by
  let f (x : ℂ) := vertices (z,x)
  have inj : Set.InjOn f ↑(earlier S z) := by
    intro x hx y hy eq
    exact uniqueNext (a:=z) (b:=x) (c:=y) (fun h => nz (h.symm ▸ (mem_filter.mp hx).1))
      (fun h => nz (h.symm ▸ (mem_filter.mp hy).1)) eq
  have dis : Disjoint (triangles S) ((earlier S z).image f) := by
    apply disjoint_left.mpr
    intro X h g
    obtain ⟨x,_,rfl⟩ := mem_image.mp g
    exact nz ((mem_powersetCard.mp (mem_filter.mp h).1).1 (by simp [f,vertices]))
  have sub : triangles S ∪ (earlier S z).image f ⊆ triangles (insert z S) := by
    intro X h
    rcases mem_union.mp h with a|b
    · obtain ⟨g,m⟩ := mem_filter.mp a
      obtain ⟨sub,k⟩ := mem_powersetCard.mp g
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (subset_insert _ _),k⟩,m⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp b
      obtain ⟨xs,_,near⟩ := mem_filter.mp hx
      have xm : x ∈ insert z S := mem_insert_of_mem xs
      have zm : z ∈ insert z S := mem_insert_self _ _
      have inside := prior hs (rotatedSite (hs.1 _ zm) (hs.1 _ xm))
        (by rw [midpointNorm]; exact near)
      exact creates (p:=(z,x)) (mem.mpr ⟨zm,xm,mem_insert_of_mem inside⟩)
        (fun e => nz ((show z = x from e).symm ▸ xs))
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at h
  exact h

end Equi.Grid
