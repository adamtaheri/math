import Straight

/- This strengthening uses only the two nonincident point/edge separators.
   The resulting *single* line through the common endpoint puts the two
   other endpoints in opposite open half-planes. Thus the resulting
   geometric certificate applies to the entire segments by linearity. -/
namespace Independent

open Graph Graph.Straight

def Through (a b c : Nat) : Prop :=
  ∃ s t : Int, proj s t c < proj s t a ∧ proj s t a < proj s t b

theorem combine (a b c : Nat) (h₁ : Separated a b c c) (h₂ : Separated a c b b) :
    Through a b c := by
  obtain ⟨u,v,h₁,_,h₂',_⟩ := h₁
  obtain ⟨s,t,h₃,_,h₄,_⟩ := h₂
  let α := proj u v c - proj u v a
  let β := proj s t b - proj s t a
  have ha : 0 < α := by unfold α; omega
  have hb : 0 < β := by unfold β; omega
  refine ⟨α*s-β*u,α*t-β*v,?_⟩
  have lin : ∀ w, proj (α*s-β*u) (α*t-β*v) w = α*proj s t w - β*proj u v w := by
    intro w
    unfold proj
    grind
  rw [lin a,lin b,lin c]
  have hc := Int.mul_lt_mul_of_pos_left h₄ ha
  have hd := Int.mul_lt_mul_of_pos_left h₂' hb
  have ident : α*(proj s t b) - β*(proj u v c) = α*(proj s t a) - β*(proj u v a) := by
    unfold α β
    grind
  omega

theorem incident_separator {a b c : Nat}
    (hab : adj a b = true) (hac : adj a c = true) (hne : b ≠ c) :
    Through a b c := by
  have ends : ∀ {i j : Nat}, adj i j = true → j < 267 ∧ j ≠ i := by
    intro i j h
    simp only [adj,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    exact ⟨h.1.1.2,h.1.2.symm⟩
  exact combine a b c (point_edge hab (ends hac).1 (ends hac).2 hne.symm)
    (point_edge hac (ends hab).1 (ends hab).2 hne)

#print axioms incident_separator
end Independent
