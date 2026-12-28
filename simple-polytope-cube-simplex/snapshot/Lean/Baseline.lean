import Geometry
import Deletion

namespace Kalai.Cell
open Finset
variable {P : Cell} {r x c i j : ℕ} {A B E : Finset ℕ}

theorem mass_mono (P : Cell) (h : A ⊆ B) : P.mass A ≤ P.mass B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem mass_child (P : Cell) (c : ℕ) (S : Finset ℕ) :
    (P.sub c).mass S ≤ P.mass S :=
  sum_le_sum fun x _ => wt_mono _ (erase_subset c (P.D x))

theorem three_parts (P : Cell) (ha : A ⊆ P.V) (hb : B ⊆ P.V) (he : E ⊆ P.V)
    (hab : Disjoint A B) (hae : Disjoint A E) (hbe : Disjoint B E) :
    P.mass A + P.mass B + P.mass E ≤ P.W := by
  calc
    _ = P.mass ((A ∪ B) ∪ E) := by
      unfold mass
      rw [sum_union (disjoint_union_left.mpr ⟨hae,hbe⟩), sum_union hab]
    _ ≤ _ := P.mass_mono (union_subset (union_subset ha hb) he)

/-- A new label meeting C repeats one of the labels reached inside C. -/
theorem repeated (h : P.Valid (r+1)) (hc : c ∈ P.L) (cb : (P.sub c).Cube)
    (hx : x ∈ (P.sub c).V) (hn : P.lab x c ∈ (P.sub c).L) :
    2 ≤ wt (P.lab x) (P.D x) := by
  obtain ⟨i, _, hm⟩ := cb _ hn
  obtain ⟨hxv, hxc⟩ := mem_sub.mp hx
  have hf := (h.step x hxv c hxc).1
  have hi := (hm x hx).mpr (fun e => hf (mem_row_sub.mp e).2)
  have hrev : ∀ y ∈ (P.sub c).V, P.lab x c ∈ (P.sub c).D y ↔ i ∉ (P.sub c).D y := by
    intro y hy
    rw [hm y hy, not_not]
  have he : P.lab x i = P.lab x c := comp_label (P := P.sub c) (h.sub hc) hx hi hrev
  exact double_weight (mem_row_sub.mp hi).2 hxc (mem_row_sub.mp hi).1 he

theorem exit_data (h : P.Valid (r+1)) (hx : x ∈ (P.sub c).V)
    (hn : P.lab x c ∉ (P.sub c).L) :
    P.go x c ∈ P.V ∧ c ∉ P.D (P.go x c) ∧
    P.D (P.go x c) ∩ (P.sub c).L = (P.sub c).D x := by
  obtain ⟨hxv, hxc⟩ := mem_sub.mp hx
  obtain ⟨hf, hv, he⟩ := h.step x hxv c hxc
  refine ⟨hv, ?_, ?_⟩
  · rw [he]
    simp [show c ≠ P.lab x c from fun e => hf (e ▸ hxc)]
  · rw [he]
    ext b
    rw [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1|h1,h2⟩
      · exact (hn (h1 ▸ h2)).elim
      · exact h1
    · exact fun hb => ⟨Or.inr hb, row_sub hx hb⟩

theorem baseline (h : P.Valid (r+1)) (hc : c ∈ P.L) (cb : (P.sub c).Cube)
    (he : E ⊆ P.V) (hce : ∀ x ∈ (P.sub c).V, x ∉ E)
    (hge : ∀ x ∈ (P.sub c).V, P.lab x c ∉ (P.sub c).L → P.go x c ∉ E) :
    2 * (P.sub c).V.card + P.mass E ≤ P.W := by
  let S := (P.sub c).V
  let good := fun x => P.lab x c ∉ (P.sub c).L
  let G := S.filter good
  let f := fun x => P.go x c
  have df : ∀ x ∈ G, f x ∈ P.V ∧ c ∉ P.D (f x) ∧
      P.D (f x) ∩ (P.sub c).L = (P.sub c).D x :=
    fun x hx => exit_data h (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have injf : Set.InjOn f ↑G := by
    intro u hu v hv huv
    apply (h.sub hc).inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
    rw [← (df u hu).2.2, ← (df v hv).2.2, huv]
  have bound : 2 * S.card ≤ P.mass S + P.mass (G.image f) := by
    have t : G.card ≤ P.mass (G.image f) := by
      rw [← card_image_of_injOn injf]
      calc
        _ = ∑ _ ∈ G.image f, (1:ℕ) := by simp
        _ ≤ _ := sum_le_sum fun _ _ => positive_weight _ _
    have u : 2 * S.card ≤ P.mass S + G.card := by
      calc
        _ = ∑ _ ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ S, (wt (P.lab x) (P.D x) + if good x then 1 else 0) := by
          apply sum_le_sum
          intro x hx
          by_cases hg : good x
          · rw [ite_eq_left hg]
            have := positive_weight (P.lab x) (P.D x)
            omega
          · rw [ite_eq_right hg, Nat.add_zero]
            exact repeated h hc cb hx (not_not.mp hg)
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [mass, G]
    exact u.trans (Nat.add_le_add_left t _)
  apply (Nat.add_le_add_right bound _).trans
  apply three_parts P _ _ he
  · refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact (df x hx).2.1 (mem_sub.mp hy).2
  · exact disjoint_left.mpr hce
  · refine disjoint_left.mpr ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hge x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · exact fun _ hx => (mem_sub.mp hx).1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (df x hx).1

end Kalai.Cell
