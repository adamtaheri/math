import EqDisk
open Finset Complex Filter
noncomputable section
namespace Equi
open scoped Classical

private lemma selfMid (a : ℂ) : mid a a = a := by
  unfold mid
  linear_combination a * uv

private lemma properMid {a c : ℂ} (h : a ≠ c) :
    a ≠ mid a c ∧ mid a c ≠ c := by
  constructor
  · intro e
    apply h
    apply mul_left_cancel₀ vne
    unfold mid at e
    linear_combination e + a * uv
  · intro e
    apply h
    exact first_mid (e.trans (selfMid c).symm)

private lemma unitV : ‖v‖ = 1 := by
  have g := Complex.normSq_eq_norm_sq v
  have h : Complex.normSq v = 1 := by
    rw [Complex.normSq_apply]
    simp only [v]
    nlinarith [sq]
  nlinarith [norm_nonneg v]

private lemma creates {P : Finset ℂ} {p : Pair} (hp : p ∈ counted P) (ne : p.1 ≠ p.2) :
    vertices p ∈ triangles P := by
  obtain ⟨a,b,c⟩ := mem.mp hp
  obtain ⟨d,e⟩ := properMid ne
  have unitU : ‖u‖ = 1 := by
    have h := congrArg norm prod
    simpa [norm_mul,unitV] using h
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,p.1,(rot p).1,p.2,rfl,?_,?_⟩
  · simpa only [vertices,insert_subset_iff,singleton_subset_iff] using
      (show p.1 ∈ P ∧ (rot p).1 ∈ P ∧ p.2 ∈ P from ⟨a,c,b⟩)
  · exact card_eq_three.mpr ⟨_,_,_,d,ne,e,rfl⟩
  · rw [dist_eq_norm,dist_eq_norm,show p.1-(rot p).1 = v*(p.1-p.2) by
          simp only [rot,mid]; linear_combination -p.1*uv,norm_mul,unitV,one_mul]
  · rw [dist_eq_norm,dist_eq_norm,show (rot p).1-p.2 = u*(p.1-p.2) by
          simp only [rot,mid]; linear_combination p.2*uv,norm_mul,unitU,one_mul]

private lemma uniqueNext {a b c : ℂ}
    (ab : a ≠ b) (ac : a ≠ c) (he : vertices (a,b) = vertices (a,c)) : b=c := by
  have hb : b ∈ vertices (a,c) := he ▸ (show b ∈ vertices (a,b) by simp [vertices])
  have hc : c ∈ vertices (a,b) := he.symm ▸ (show c ∈ vertices (a,c) by simp [vertices])
  simp only [vertices,rot,mem_insert,mem_singleton] at hb hc
  by_contra bc
  have b1 := (hb.resolve_left ab.symm).resolve_right bc
  have c1 := (hc.resolve_left ac.symm).resolve_right (Ne.symm bc)
  have vn : 1+v ≠ 0 := by
    intro e
    have := congrArg re e
    norm_num [v] at this
  apply bc
  apply mul_left_cancel₀ vn
  unfold mid at b1 c1
  linear_combination b1-c1

private lemma exactFiber {P X : Finset ℂ} (hx : X ∈ triangles P) :
    ((counted P).filter fun p => vertices p = X).card = 3 := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
  obtain ⟨p,hp,rfl⟩ := lift hx
  have inj : Set.InjOn Prod.fst (↑((counted P).filter fun q => vertices q = vertices p) : Set Pair) := by
    have aux (q : Pair) (h : vertices q = vertices p) : q.1 ≠ q.2 := by
      rw [←h] at size
      intro g
      simp [vertices,rot,g,selfMid] at size
    rintro ⟨a,b⟩ h ⟨c,d⟩ g he
    change a = c at he
    subst c
    have h₁ := (mem_filter.mp h).2
    have h₂ := (mem_filter.mp g).2
    exact Prod.ext rfl (uniqueNext (aux _ h₁) (aux _ h₂) (h₁.trans h₂.symm))
  have eq : (((counted P).filter fun q => vertices q = vertices p).image Prod.fst) = vertices p := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      rw [← (mem_filter.mp hq).2]
      simp [vertices]
    · intro z hz
      simp only [vertices,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      · exact mem_image.mpr ⟨rot p,mem_filter.mpr ⟨rotates hp,verts_rot p⟩,rfl⟩
      · exact mem_image.mpr ⟨rot (rot p),mem_filter.mpr ⟨rotates (rotates hp),
          (verts_rot _).trans (verts_rot p)⟩,by rw [r2]⟩
  rw [←card_image_of_injOn inj,eq,size]

/-- Exact multiplicity including the diagonal. -/
theorem exact_rotation_count (P : Finset ℂ) :
    (counted P).card = 3 * (triangles P).card + P.card := by
  let F (p : Pair) := vertices p ∈ triangles P
  have sum : ((counted P).filter F).card = 3 * (triangles P).card := by
    have e := Finset.sum_congr (rfl : triangles P = triangles P) (fun X h => exactFiber h)
    rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at e
    exact e
  have diag : ((counted P).filter fun p => ¬ F p) = P.image (fun a => (a,a)) := by
    ext p
    constructor
    · intro h
      have m := mem_filter.mp h
      have eq : p.1 = p.2 := by_contra fun ne => m.2 (creates m.1 ne)
      exact mem_image.mpr ⟨p.1,(mem.mp m.1).1,Prod.ext rfl eq⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem.mpr ⟨ha,ha,by simpa only [rot,selfMid] using ha⟩,?_⟩
      intro t
      have := (mem_powersetCard.mp (mem_filter.mp t).1).2
      simp [vertices,rot,selfMid] at this
  have t := filter_card_add_filter_neg_card_eq_card (s:=counted P) F
  rw [diag,card_image_of_injective _ (fun a b h => congrArg Prod.fst h),sum] at t
  exact t.symm
end Equi
