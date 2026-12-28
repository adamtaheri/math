import Frontier.Tree
import Frontier.Reverse

/-! # Coherent infinite histories and their population paths

At each depth we observe a finite history. Forgetting one generation gives
the parent map, and forgetting any number of generations gives the same
observations of the population at all earlier times.
-/
noncomputable section
namespace «GL».Law.History
open MeasureTheory Set
open scoped Classical

variable {I J : Type}

/-- Transport a history between two expressions for its depth. -/
def reindex {m n : ℕ} (h : m = n) (t : History I J m) : History I J n := h ▸ t

private theorem reindex_none {m n : ℕ} (h : m + 1 = n + 1) :
    reindex (I := I) (J := J) h none = none := by
  obtain rfl := Nat.succ.inj h
  rfl

private theorem reindex_some {m n : ℕ} (h : m + 1 = n + 1)
    (w : J → I) (t : J → History I J m) :
    reindex (I := I) (J := J) h (some (w, t)) =
      some (w, fun j => reindex (Nat.succ.inj h) (t j)) := by
  obtain rfl := Nat.succ.inj h
  rfl

theorem restrict_zero (n : ℕ) (t : History I J (0 + n)) :
    restrict 0 n t = reindex (Nat.zero_add n) t := by
  induction n with
  | zero =>
    change Unit at t
    cases t
    rfl
  | succ n ih =>
    change Option ((J → I) × (J → History I J (0 + n))) at t
    rcases t with _ | ⟨w, t⟩
    · rw [reindex_none]
      rfl
    · rw [reindex_some]
      simp only [restrict, ih]

theorem restrict_add (r s n : ℕ) (t : History I J (r + s + n)) :
    restrict (r + s) n t =
      restrict s n (restrict r (s + n) (reindex (Nat.add_assoc r s n) t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Option ((J → I) × (J → History I J (r + s + n))) at t
    rcases t with _ | ⟨w, t⟩
    · rw [reindex_none]
      rfl
    · rw [reindex_some]
      simp only [restrict, ih]
      rfl

/-- Forget one generation. The transport changes the depth expression from
`n + 1` (used by `Tree.Path`) to `1 + n` (used by `restrict`). -/
abbrev parent (I J : Type) (n : ℕ) (t : History I J (n + 1)) : History I J n :=
  restrict 1 n (reindex (Nat.add_comm n 1) t)

abbrev Infinite (I J : Type) := Tree.Path (parent I J)

theorem reindex_at (ω : Infinite I J) {m n : ℕ} (h : m = n) :
    reindex h (ω.atLevel m) = ω.atLevel n := by
  subst n
  rfl

theorem restrict_at (ω : Infinite I J) (r n : ℕ) :
    restrict r n (ω.atLevel (r + n)) = ω.atLevel n := by
  induction r generalizing n with
  | zero => rw [restrict_zero, reindex_at]
  | succ r ih =>
    rw [restrict_add, reindex_at, ih]
    have h := ω.consistent n
    unfold parent at h
    rw [reindex_at] at h
    exact h

/-- Eventual extinction means that some finite generation is empty. -/
def extinct (I J : Type) : Set (Infinite I J) :=
  {ω | ∃ n, ¬survives n (ω.atLevel n)}

variable [Fintype I] [DecidableEq I] [Fintype J]

theorem parent_mass (δ : I → ℝ) (p : I → (J → I) → ℝ) (h : ∀ i, δ i + ∑ w, p i w = 1)
    (i : I) (n : ℕ) (u : History I J n) :
    (∑ t with parent I J n t = u, mass δ p (n + 1) i t) = mass δ p n i u := by
  suffices ∀ m (e : m = 1 + n),
      (∑ t with restrict 1 n (reindex e t) = u, mass δ p m i t) = mass δ p n i u from
    this (n + 1) (Nat.add_comm n 1)
  intro m e
  subst m
  exact restrict_mass δ p h 1 n i u

/-- Every predicate on a single finite history defines a measurable event. -/
theorem measurable_atLevel (n : ℕ) (P : History I J n → Prop) :
    MeasurableSet {ω : Infinite I J | P (ω.atLevel n)} := by
  have h : {ω : Infinite I J | P (ω.atLevel n)} =
      ⋃ t : History I J n, ⋃ _ : P t, Tree.cyl (parent I J) n t := by
    ext ω
    simp [Tree.cyl]
  rw [h]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => Tree.measurable_cyl _ n t

/-- The population sequence obtained by counting individuals at each depth. -/
def population (i : I) (ω : Infinite I J) (n : ℕ) : I → ℕ :=
  path n i (ω.atLevel n) (Fin.last n)

theorem measurable_population (i : I) : Measurable (population (J := J) i) := by
  refine measurable_pi_lambda _ fun n s _ => ?_
  exact measurable_atLevel n (fun t => path n i t (Fin.last n) ∈ s)

omit [Fintype I] in
theorem path_zero (n : ℕ) (i : I) (t : History I J n) :
    path n i t 0 = fun k => if i = k then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change Option ((J → I) × (J → History I J n)) at t
    rcases t with _ | ⟨w, t⟩ <;> rfl

omit [Fintype I] in
theorem path_restrict (r n : ℕ) (i : I) (t : History I J (r + n)) (s : Fin (n + 1)) :
    path n i (restrict r n t) s =
      path (r + n) i t (s.castLE (Nat.succ_le_succ (Nat.le_add_left n r))) := by
  induction n generalizing i with
  | zero =>
    rw [show s = 0 from Fin.ext (by omega), Fin.castLE_zero, path_zero, path_zero]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) s
    · rw [Fin.castLE_zero, path_zero, path_zero]
    · change Option ((J → I) × (J → History I J (r + n))) at t
      rw [Fin.castLE_succ]
      rcases t with _ | ⟨w, t⟩
      · rfl
      · simp only [restrict, path, Fin.cases_succ, ih]
        rfl

omit [Fintype I] in
theorem population_le (i : I) (ω : Infinite I J) {m n : ℕ} (h : m ≤ n) :
    population i ω m = path n i (ω.atLevel n) ⟨m, Nat.lt_succ_of_le h⟩ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [population, ← restrict_at ω r m, path_restrict]
  rfl

omit [Fintype I] in
theorem population_prefix (i : I) (ω : Infinite I J) (n : ℕ) :
    (fun s : Fin (n + 1) => population i ω s.val) = path n i (ω.atLevel n) := by
  funext s
  exact population_le i ω (Nat.le_of_lt_succ s.isLt)

omit [Fintype I] in
theorem extinct_iff (i : I) (ω : Infinite I J) :
    ω ∈ extinct I J ↔ ∃ n, population i ω n = 0 := by
  unfold extinct
  simp only [mem_setOf_eq]
  refine exists_congr fun n => ?_
  rw [survives_iff n i]
  simp [funext_iff, population]

/-- The event on population sequences used when conditioning their law. -/
def populationExtinct (I : Type) : Set (ℕ → I → ℕ) := {z | ∃ n, z n = 0}

end «GL».Law.History
