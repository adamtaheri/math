import Edges
import Cuts

namespace Graph

/-- Literal edge relation restricted to surviving vertices. -/
def StepIn (D : Nat → Prop) (u v : Nat) : Prop :=
  u < 267 ∧ v < 267 ∧ ¬ D u ∧ ¬ D v ∧ ((u,v) ∈ edges267 ∨ (v,u) ∈ edges267)

theorem step_sym {D : Nat → Prop} {u v : Nat} (h : StepIn D u v) : StepIn D v u :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, Or.symm h.2.2.2.2⟩

theorem walk_sym {D : Nat → Prop} {u v : Nat} (h : Relation.TransGen (StepIn D) u v) :
    Relation.TransGen (StepIn D) v u := by
  induction h with
  | single e => exact .single (step_sym e)
  | tail _ e ih => exact .trans (.single (step_sym e)) ih

theorem walk_of_joined {D : Nat → Prop} {u v : Nat} (h : Joined D u v) :
    u = v ∨ Relation.TransGen (StepIn D) u v := by
  induction h with
  | stay _ _ => exact .inl rfl
  | link hu hv su sv edge =>
    exact .inr (.single ⟨hu,hv,su,sv,(adj_iff_edges _ _).mp edge⟩)
  | rev _ ih =>
    rcases ih with e | w
    · exact .inl e.symm
    · exact .inr (walk_sym w)
  | glue _ _ ih jh =>
    rcases ih with rfl | p
    · exact jh
    rcases jh with rfl | q
    · exact .inr p
    · exact .inr (.trans p q)

/-- At least one of the first five vertices survives. -/
theorem survives {D : Nat → Prop} (hd : Small D) : ∃ x, x < 267 ∧ ¬ D x := by
  obtain ⟨d,len,sub⟩ := hd
  obtain ⟨p,hp,ok⟩ := untouched (ps := [[0],[1],[2],[3],[4]]) (by rfl) d (Nat.lt_succ_of_le len)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,by decide,fun h => ok _ List.mem_cons_self (sub _ h)⟩

/-- Nonempty and connected after every deletion of at most four vertices.
    The walk uses the standard Lean transitive closure of the literal edge relation. -/
theorem literal_five_connected (D : Nat → Prop)
    (hd : ∃ d : List Nat, d.length ≤ 4 ∧ ∀ x, D x → x ∈ d) :
    (∃ x, x < 267 ∧ ¬ D x) ∧
    ∀ u v, u < 267 → v < 267 → ¬ D u → ¬ D v → u ≠ v →
      Relation.TransGen (StepIn D) u v := by
  refine ⟨survives hd, ?_⟩
  intro u v hu hv su sv ne
  exact (walk_of_joined (five_connected D hd u hu su v hv sv)).resolve_left ne

#print axioms literal_five_connected

end Graph
