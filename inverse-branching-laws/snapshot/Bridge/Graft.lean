import Bridge.Setup

/-! # Assembling infinite histories from a first word and its subtrees -/
noncomputable section
namespace «GL».Unrestricted
open MeasureTheory Law Law.History
open scoped Classical

variable {I J : Type}

private theorem transport_some {m n : ℕ} (h : m + 1 = n + 1)
    (w : J → I) (t : J → History I J m) :
    reindex (I := I) (J := J) h (some (w, t)) =
      some (w, fun j => reindex (Nat.succ.inj h) (t j)) := by
  obtain rfl := Nat.succ.inj h
  rfl

private theorem transport_none {m n : ℕ} (h : m + 1 = n + 1) :
    reindex (I := I) (J := J) h none = none := by
  obtain rfl := Nat.succ.inj h
  rfl

def graft (w : J → I) (z : J → Infinite I J) : Infinite I J where
  atLevel
    | 0 => ()
    | r + 1 => some (w, fun j => (z j).atLevel r)
  consistent := by
    rintro (_|r)
    · rfl
    unfold parent
    rw [transport_some]
    exact congrArg (fun t => some (w, t)) (funext fun j => (z j).consistent r)

def dead (I J : Type) : Infinite I J where
  atLevel
    | 0 => ()
    | _ + 1 => none
  consistent := by
    rintro (_|r)
    · rfl
    unfold parent
    rw [transport_none]
    rfl

theorem level_graft (w : J → I) (z : J → Infinite I J) (r : ℕ) :
    (graft w z).atLevel (r+1) = some (w, fun j => (z j).atLevel r) := rfl

theorem level_dead (r : ℕ) : (dead I J).atLevel (r+1) = none := rfl

variable [Fintype J]

theorem measurable_graft (w : J → I) : Measurable (graft w) := by
  apply Tree.measurable_path
  rintro (_|r) t
  · change Unit at t
    cases t
    change MeasurableSet {_z : J → Infinite I J | () = ()}
    simp
  change Option ((J → I) × (J → History I J r)) at t
  change MeasurableSet {z : J → Infinite I J | some (w, fun j => (z j).atLevel r) = t}
  rcases t with _ | ⟨v, t⟩
  · simp
  by_cases h : w = v
  · simp only [Option.some.injEq, Prod.mk.injEq, h, true_and, funext_iff, Set.setOf_forall]
    exact MeasurableSet.iInter fun j =>
      (measurable_pi_apply (X := fun _ : J => Infinite I J) j)
        (Tree.measurable_cyl (parent I J) r (t j))
  · simp [h]

variable [DecidableEq I]

theorem pop_graft (i : I) (w : J → I) (z : J → Infinite I J) (r : ℕ) (k : I) :
    population i (graft w z) (r+1) k = ∑ j, population (w j) (z j) r k := by
  simp only [population, level_graft, ← Fin.succ_last, path, Fin.cases_succ]

theorem pop_dead (i : I) (r : ℕ) : population i (dead I J) (r+1) = 0 := by
  funext k
  simp only [population, level_dead, ← Fin.succ_last, path, Fin.cases_succ, Pi.zero_apply]

theorem first_graft (i : I) (w : J → I) (z : J → Infinite I J) :
    population i (graft w z) 1 = Law.count w := by
  funext k
  exact pop_graft i w z 0 k

end «GL».Unrestricted
