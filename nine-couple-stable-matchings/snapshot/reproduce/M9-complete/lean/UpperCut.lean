import Init

/-!
# A backward exclusion certificate for the upper search

Each row is a list of coordinate indices. Duplicates represent multiplicities.
We use a common index type, with unused coordinates padded by zero.
Vertices may be physical prefixes. Then all stored values and operations
are pulled back from the abstract state and its budget coordinate.
-/

namespace MarriageUpper

variable {I X : Type}

def dot (v : I → Nat) : List I → Nat
  | [] => 0
  | i :: is => v i + dot v is

def pull (A : I → List I) : List I → List I
  | [] => []
  | i :: is => A i ++ pull A is

theorem dot_mono {u v : I → Nat} (huv : ∀ i, u i ≤ v i) (row : List I) :
    dot u row ≤ dot v row := by
  induction row with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (huv i) ih

theorem dot_append (v : I → Nat) (a b : List I) :
    dot v (a ++ b) = dot v a + dot v b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons i a ih =>
    change v i + dot v (a ++ b) = (v i + dot v a) + dot v b
    rw [ih, Nat.add_assoc]

theorem pull_exact {u v : I → Nat} {A : I → List I}
    (eqn : ∀ i, v i = dot u (A i)) (row : List I) :
    dot u (pull A row) = dot v row := by
  induction row with
  | nil => rfl
  | cons i row ih =>
    change dot u (A i ++ pull A row) = v i + dot v row
    rw [dot_append, ih, eqn i]

inductive Path (R : X → X → Prop) : X → X → Prop where
  | stop (x) : Path R x x
  | step {x y z} : R x y → Path R y z → Path R x z

structure System (X I : Type) where
  edge : X → X → Prop
  h : X → I → Nat
  U : X → I → Nat
  A : X → X → I → List I
  full : I
  extra : X → X → List I
  G : X → Nat

namespace System

variable (S : System X I)

def score (x : X) := S.h x S.full
def cap (x : X) := S.U x S.full
def delta (x y : X) := dot (S.U x) (S.extra x y)
def live (T : Nat) (x : X) := T ≤ S.cap x + S.G x
def useful (T : Nat) (x y : X) :=
  T ≤ S.cap x + S.delta x y + S.G y

structure Valid : Prop where
  ceiling : ∀ x i, S.h x i ≤ S.U x i
  exactRows : ∀ x y, S.edge x y → ∀ i, S.h y i = dot (S.h x) (S.A x y i)
  fullRow : ∀ x y, S.edge x y → S.A x y S.full = S.extra x y ++ [S.full]

/-- This conditional form permits a restricted recomputation after removing
    over-budget vertices. It only needs edges into a live successor whose
    ceiling plus remaining potential reaches the threshold. -/
def Bellman (T : Nat) : Prop :=
  ∀ x y, S.edge x y → S.live T y → S.useful T x y →
    S.delta x y + S.G y ≤ S.G x

def Kept (T : Nat) (x y : X) : Prop :=
  S.edge x y ∧ S.live T x ∧ S.live T y ∧ S.useful T x y

theorem increment (ok : S.Valid) {x y} (e : S.edge x y) :
    S.score y ≤ S.score x + S.delta x y := by
  change S.h y S.full ≤ S.h x S.full + dot (S.U x) (S.extra x y)
  rw [ok.exactRows x y e S.full, ok.fullRow x y e, dot_append]
  change dot (S.h x) (S.extra x y) + S.h x S.full ≤ _
  rw [Nat.add_comm]
  exact Nat.add_le_add (Nat.le_refl _) (dot_mono (ok.ceiling x) _)

/-- A complete candidate as seen from the current backward vertex. The
    stop rule selects the full coordinate. Each step computes the exact
    pulled-back row and tests it against the earlier forward ceiling. -/
inductive Residual (T : Nat) : X → X → List I → Prop where
  | stop (z) (top : T ≤ S.cap z) (alive : S.live T z) :
      Residual T z z [S.full]
  | step {x y z row} (kept : S.Kept T x y)
      (tail : Residual T y z row)
      (enough : T ≤ dot (S.U x) (pull (S.A x y) row)) :
      Residual T x z (pull (S.A x y) row)

theorem residual_path {T x z w} (h : S.Residual T x z w) :
    Path (S.Kept T) x z := by
  induction h with
  | stop _ _ _ => exact .stop _
  | step kept _ _ ih => exact .step kept ih

/-- A high-scoring actual path survives every vertex test, edge test and
    suffix row test. Its suffix rows evaluate exactly on the actual vectors. -/
theorem survives (ok : S.Valid) {T : Nat} (b : S.Bellman T)
    {x z : X} (p : Path S.edge x z) (hit : T ≤ S.score z) :
    S.score z ≤ S.score x + S.G x ∧ S.live T x ∧
      ∃ row, S.Residual T x z row ∧ dot (S.h x) row = S.score z := by
  induction p with
  | stop z =>
    have top : T ≤ S.cap z := Nat.le_trans hit (ok.ceiling z S.full)
    have alive : S.live T z := Nat.le_trans top (Nat.le_add_right _ _)
    exact ⟨Nat.le_add_right _ _, alive, [S.full], .stop z top alive, rfl⟩
  | @step x y z e _ ih =>
    obtain ⟨tailBound, aliveY, row, tail, exactTail⟩ := ih hit
    have prefixBound : S.score z ≤ S.score x + S.delta x y + S.G y :=
      Nat.le_trans tailBound (Nat.add_le_add (S.increment ok e) (Nat.le_refl _))
    have useful : S.useful T x y :=
      Nat.le_trans (Nat.le_trans hit prefixBound)
        (Nat.add_le_add (Nat.add_le_add (ok.ceiling x S.full) (Nat.le_refl _))
          (Nat.le_refl _))
    have bound : S.score z ≤ S.score x + S.G x := by
      rw [Nat.add_assoc] at prefixBound
      exact Nat.le_trans prefixBound
        (Nat.add_le_add (Nat.le_refl _) (b x y e aliveY useful))
    have aliveX : S.live T x :=
      Nat.le_trans (Nat.le_trans hit bound)
        (Nat.add_le_add (ok.ceiling x S.full) (Nat.le_refl _))
    have exactRow : dot (S.h x) (pull (S.A x y) row) = S.score z :=
      (pull_exact (ok.exactRows x y e) row).trans exactTail
    have enough : T ≤ dot (S.U x) (pull (S.A x y) row) :=
      Nat.le_trans (Nat.le_trans hit (Nat.le_of_eq exactRow.symm))
        (dot_mono (ok.ceiling x) _)
    exact ⟨bound, aliveX, _, .step ⟨e, aliveX, aliveY, useful⟩ tail enough, exactRow⟩

theorem exclude (ok : S.Valid) {T : Nat} (b : S.Bellman T)
    {x z : X} (p : Path S.edge x z)
    (none : ∀ w, ¬ S.Residual T x z w) : S.score z < T := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨_, _, row, survivesRow, _⟩ := S.survives ok b p hit
  exact none row survivesRow

theorem profile_bound {Profile : Type} (count : Profile → Nat)
    (ok : S.Valid) {T : Nat} (b : S.Bellman T) (root : X)
    (cover : ∀ p, ∃ z, Path S.edge root z ∧ count p ≤ S.score z)
    (none : ∀ z w, ¬ S.Residual T root z w) :
    ∀ p, count p < T := by
  intro p
  obtain ⟨z, path, ub⟩ := cover p
  exact Nat.lt_of_le_of_lt ub (S.exclude ok b path (none z))

/-- An elementary maximum to keep the audit free of extensionality axioms. -/
def chooseMax (a b : Nat) : Nat := if a ≤ b then b else a

theorem left_le (a b : Nat) : a ≤ chooseMax a b := by
  unfold chooseMax
  split
  · assumption
  · exact Nat.le_refl _

theorem right_le (a b : Nat) : b ≤ chooseMax a b := by
  unfold chooseMax
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge (by assumption)

/-- Finite maximum, with zero available for voluntary termination. -/
def largest (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => chooseMax (f x) (largest f xs)

theorem largest_ge (f : X → Nat) {x : X} {xs : List X} (h : x ∈ xs) :
    f x ≤ largest f xs := by
  induction h with
  | head _ => exact left_le _ _
  | tail _ _ ih => exact Nat.le_trans ih (right_le _ _)

/-- Sufficient data for the Bellman hypothesis. Overinclusive lists and
    conservative upper estimates of the finite maximum are allowed. -/
theorem bellman_of_lists {T : Nat} (next : X → List X)
    (covers : ∀ x y, S.edge x y → S.live T y → S.useful T x y → y ∈ next x)
    (majorizes : ∀ x, largest (fun y => S.delta x y + S.G y) (next x) ≤ S.G x) :
    S.Bellman T := by
  intro x y e liveY useful
  exact Nat.le_trans
    (largest_ge (fun a => S.delta x a + S.G a) (covers x y e liveY useful))
    (majorizes x)

/-- The second pass uses the first pass's retained arcs, the smaller
    budget and a new continuation estimate. -/
def restricted (T : Nat) (cost : X → Nat) (limit : Nat) (gain : X → Nat) :
    System X I :=
  { S with
    edge := fun x y => S.Kept T x y ∧ cost x ≤ limit ∧ cost y ≤ limit
    G := gain }

theorem restricted_valid (ok : S.Valid) (T : Nat) (cost : X → Nat) (limit : Nat)
    (gain : X → Nat) : (S.restricted T cost limit gain).Valid := by
  exact ⟨ok.ceiling, fun x y e => ok.exactRows x y e.1.1,
    fun x y e => ok.fullRow x y e.1.1⟩

theorem restrict_path {T : Nat} {cost : X → Nat} {limit : Nat} (gain : X → Nat)
    (increasing : ∀ x y, S.edge x y → cost x ≤ cost y)
    {x z : X} (p : Path (S.Kept T) x z) (afford : cost z ≤ limit) :
    cost x ≤ limit ∧ Path (S.restricted T cost limit gain).edge x z := by
  induction p with
  | stop _ => exact ⟨afford, .stop _⟩
  | @step x y z e _ ih =>
    obtain ⟨cy, path⟩ := ih afford
    have cx := Nat.le_trans (increasing x y e.1) cy
    exact ⟨cx, .step ⟨e, cx, cy⟩ path⟩

/-- Soundness of truncating an already cut graph and cutting it again.
    The second Bellman estimate is required only for its own useful arcs.
    The vacuous start-to-start path is allowed at both passes. -/
theorem two_pass_exclude (ok : S.Valid) {T : Nat} (b : S.Bellman T)
    {cost : X → Nat} {limit : Nat} {gain : X → Nat}
    (increasing : ∀ x y, S.edge x y → cost x ≤ cost y)
    (b' : (S.restricted T cost limit gain).Bellman T) {x z : X}
    (p : Path S.edge x z) (afford : cost z ≤ limit)
    (none : ∀ w, ¬ (S.restricted T cost limit gain).Residual T x z w) :
    S.score z < T := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨_, _, _, h, _⟩ := S.survives ok b p hit
  have keptPath := S.residual_path h
  have shortPath := (S.restrict_path gain increasing keptPath afford).2
  have small := (S.restricted T cost limit gain).exclude
    (S.restricted_valid ok T cost limit gain) b' shortPath none
  exact Nat.not_le.mpr small hit

/-- Specialization of the full search at threshold 461. Profiles, the
    chain representation and the finite exclusion are parameters. -/
theorem at_most_460 {Profile : Type} (count : Profile → Nat)
    (ok : S.Valid) (b : S.Bellman 461) (root : X)
    (cover : ∀ p, ∃ z, Path S.edge root z ∧ count p ≤ S.score z)
    (none : ∀ z w, ¬ S.Residual 461 root z w) :
    ∀ p, count p ≤ 460 := by
  intro p
  exact Nat.le_of_lt_succ (S.profile_bound count ok b root cover none p)

end System
end MarriageUpper

#print axioms MarriageUpper.dot_mono
#print axioms MarriageUpper.pull_exact
#print axioms MarriageUpper.System.bellman_of_lists
#print axioms MarriageUpper.System.survives
#print axioms MarriageUpper.System.profile_bound
#print axioms MarriageUpper.System.two_pass_exclude
#print axioms MarriageUpper.System.at_most_460
