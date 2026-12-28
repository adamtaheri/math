import Verifier
import Extension

namespace Rainbow6.Charge.Cert
variable {V C : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [DecidableEq C] {col : V → V → C}

theorem branch_sound {b : Config} {s : State} {v : Nat → V} {c : Nat → C} {rs : List Row}
    (H : Minimal G col) (R : Real G col b s v c) (hs : b.special < s.n)
    (ho : coverOK b s rs = true) (ha : rs.all (attached s) = true) :
    ∃ t ∈ branches s rs, ∃ v' c', Real G col b t v' c' := by
  obtain ⟨r,hr,hx,hy,hc,t,ht,hty,htc⟩ := cover_sound H R ho
  have he : ∀ i j a, (i,j,a) ∈ s.es → (i = r.x → j ∈ r.ys) ∧ (j = r.x → i ∈ r.ys) := by
    intro i j a hij
    have hh := List.all_eq_true.mp (List.all_eq_true.mp ha r hr) (i,j,a) hij
    simp at hh
    exact ⟨fun h => hh.1.resolve_left (not_not.mpr h), fun h => hh.2.resolve_left (not_not.mpr h)⟩
  obtain ⟨y,z,yn,zk,yx,ynot,znot,hcol,vs,cs,hreal⟩ :=
    step_sound H R hs hx hy hc ht hty htc he
  refine ⟨s.add r.x y z,?_,vs,cs,hreal⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,hr, List.mem_flatMap.mpr ⟨y,List.mem_range.mpr (Nat.lt_succ_of_le yn),?_⟩⟩
  rw [ite_eq_right (by simp [yx,ynot])]
  refine List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le zk),?_⟩,rfl⟩
  rw [Bool.and_eq_true]
  refine ⟨by simp [znot],List.all_eq_true.mpr ?_⟩
  rintro ⟨i,j,a⟩ hij
  have := hcol i j a hij
  simp only [Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,Bool.and_eq_true]
  exact or_iff_not_imp_left.mpr (by simpa [and_assoc] using this)

theorem visit_sound {b : Config} {d : Digits} {n : Nat} {s : State} {i j : Nat}
    (H : Minimal G col) (h : visit b d n s i = some j) : Unseen G col b s := by
  induction n generalizing i j s with
  | zero => simp [visit] at h
  | succ n ih =>
    intro v c R
    simp only [visit] at h
    split at h
    · split at h
      · exact bad_sound H R (by assumption)
      · contradiction
    · split at h
      · rename_i ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨t,ht,v',c',hr⟩ := branch_sound H R ok.1.1 ok.1.2 ok.2
        obtain ⟨i',j',h'⟩ := consumed h t ht
        exact ih h' v' c' hr
      · contradiction

theorem verify_sound {b : Config} {s : State} {data : String}
    (H : Minimal G col) (h : verify b s data = true) : Unseen G col b s := by
  simp only [verify,beq_iff_eq] at h
  exact visit_sound H h

#print axioms verify_sound
end Rainbow6.Charge.Cert

