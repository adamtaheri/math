import Straight
import Sphere
import LiteralCuts
import Exact
namespace Cert

def inc (lo : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a,b)::t => decide (lo ≤ 267*a+b) && inc (267*a+b+1) t

theorem distinct {lo : Nat} {E : List (Nat × Nat)} (h : inc lo E = true) :
    E.Nodup ∧ ∀ e ∈ E, lo ≤ 267*e.1 + e.2 := by
  induction E generalizing lo with
  | nil => simp
  | cons x t ih =>
    obtain ⟨a,b⟩ := x
    rw [inc,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨nd,all⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun e => Nat.not_succ_le_self _ (all _ e),nd⟩,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact h.1
    · exact Nat.le_trans (Nat.le_succ_of_le h.1) (all _ mem)

set_option maxRecDepth 8000 in
theorem unique : Graph.edges267.Nodup :=
  (distinct (lo:=0) (E:=Graph.edges267) (by decide +kernel)).1

/-- One graph throughout. The sphere assertion uses a rotation system with triangular
    faces. A cycle uses at least three distinct vertices and closes via literal edges. -/
theorem answer :
    6 ≤ 267 ∧ 2*133 < 267 ∧
    Graph.edges267.length = 795 ∧ Graph.edges267.Nodup ∧
    (∀ u v, (u,v) ∈ Graph.edges267 → u < v ∧ v < 267) ∧
    (∀ u v, Graph.adj u v = true ↔ edge u v) ∧
    (∃ r, Plane267.SphereMap r) ∧
    Graph.Straight.IntegerDrawing ∧
    (∀ D : Nat → Prop, (∃ d : List Nat, d.length ≤ 4 ∧ ∀ x, D x → x ∈ d) →
       (∃ x, x < 267 ∧ ¬ D x) ∧
       ∀ u v, u < 267 → v < 267 → ¬ D u → ¬ D v → u ≠ v →
         Relation.TransGen (Graph.StepIn D) u v) ∧
    (∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < 267) → 134 ≤ L.length → HasCycle L) ∧
    (∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, x < 267) ∧ L.length = 133 ∧ ¬ HasCycle L) :=
  ⟨by decide,by decide,Graph.edge_count,unique,fun _ _ => Graph.edge_bounds,
    Graph.adj_iff_edges,Plane267.combinatorial_planarity,Graph.Straight.integer_drawing,
    Graph.literal_five_connected,cycle_of_large,matching⟩
#print axioms answer
end Cert
