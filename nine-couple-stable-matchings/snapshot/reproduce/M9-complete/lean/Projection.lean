import Root
/- The mathematical pruning rules of the forward projection.
   The graph checks and specific table data remain external. -/
namespace MarriageUpper.System
variable {X I : Type} (S : System X I)

structure Projection (T : Nat) where
  track : X → I → Prop
  proper : ∀ x, ¬ track x S.full
  rows : ∀ x y, S.Kept T x y → ∀ i, track y i → ∀ j ∈ S.A x y i, track x j
  last : ∀ x y, S.Kept T x y → ∀ j ∈ S.extra x y, track x j

variable {T : Nat} (R : S.Projection T)

def same (x : X) (u v : I → Nat) := ∀ i, R.track x i → u i = v i

def applyRows (x y : X) (v : I → Nat) (i : I) := dot v (S.A x y i)

theorem dot_same {x : X} {u v : I → Nat} (eq : S.same R x u v) (l : List I)
    (all : ∀ j ∈ l, R.track x j) : dot u l = dot v l := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    rw [dot,dot,eq i (all i (by simp)),ih (fun j h => all j (by simp [h]))]

theorem preserve {x y : X} (e : S.Kept T x y)
    {u v : I → Nat} (eq : S.same R x u v) :
    S.same R y (S.applyRows x y u) (S.applyRows x y v) ∧
      dot u (S.extra x y) = dot v (S.extra x y) := by
  exact ⟨fun i hi => S.dot_same R eq _ (R.rows x y e i hi),
    S.dot_same R eq _ (R.last x y e)⟩

inductive Trail (edge : X → X → Prop) : X → X → Type where
  | stop (x) : Trail edge x x
  | step {x y z} : edge x y → Trail edge y z → Trail edge x z

def Continue : {x z : X} → Trail (S.Kept T) x z → (I → Nat) → (I → Nat)
  | _,_, .stop _, u => u
  | _,_, .step (x:=x) (y:=y) _ tail, u => Continue tail (S.applyRows x y u)

/-- Changes outside the projected key preserve the score difference
    over any common numerical continuation. -/
theorem difference (ok : S.Valid) {x z : X} (p : Trail (S.Kept T) x z)
    {u v : I → Nat} (eq : S.same R x u v) :
    S.Continue p u S.full + v S.full = S.Continue p v S.full + u S.full := by
  induction p generalizing u v with
  | stop => rw [Continue,Continue,Nat.add_comm]
  | @step x y z e tail ih =>
    obtain ⟨agrees,d⟩ := S.preserve R e eq
    have h := ih agrees
    have last (w : I → Nat) :
        S.applyRows x y w S.full = dot w (S.extra x y) + w S.full := by
      rw [applyRows,ok.fullRow x y e.1,dot_append]
      rfl
    rw [last,last,d] at h
    rw [Continue,Continue]
    omega

def increase (x y : X) := dot (S.h x) (S.extra x y)
theorem exact_gain (ok : S.Valid) {x y : X} (e : S.edge x y) :
    S.score y = S.score x + S.increase x y := by
  unfold score increase
  rw [ok.exactRows x y e S.full,ok.fullRow x y e,dot_append,Nat.add_comm (dot _ _)]
  rfl

/-- A projected state is indexed here by the physical prefix whose key it represents.
    The maximum in the table can come from a different history. -/
structure Sweep (X : Type) where
  cost : X → Nat
  built : X → Prop
  peak : X → Nat
  link : X → X → Prop
  active : X → Prop
  gain : X → Nat
  saved : X → X → Prop

variable (D : Sweep X)
structure Verified (T K : Nat) : Prop where
  -- The exact tuple step must be stored when it passes the forward test.
  forward : ∀ x y, S.Kept T x y → D.built x →
    T ≤ D.peak x + S.increase x y + S.G y →
    D.built y ∧ D.peak x + S.increase x y ≤ D.peak y ∧ D.link x y
  terminal : ∀ z, D.built z → D.cost z = K → T ≤ D.peak z → D.active z
  -- The descending sweep tests against the aggregate peak.
  backwards : ∀ x y, D.link x y → D.active y →
    T ≤ D.peak x + S.increase x y + D.gain y →
    D.active x ∧ D.saved x y ∧ S.increase x y + D.gain y ≤ D.gain x

def possible (T : Nat) (x y : X) :=
  D.saved x y ∧ T ≤ S.score x + S.increase x y + D.gain y

/-- Forward reach followed by backward gain pruning preserves a true high
    path. The final stepping condition uses each prefix's own score. -/
theorem projected_path {K : Nat} (ok : S.Valid) (old : S.Bellman T)
    (checked : S.Verified D T K) {x z : X}
    (p : Path S.edge x z) (ending : D.cost z = K) (hit : T ≤ S.score z)
    (root : D.built x) (dominates : S.score x ≤ D.peak x) :
    D.active x ∧ S.score z ≤ S.score x + D.gain x ∧ Path (S.possible D T) x z := by
  induction p with
  | stop z =>
    exact ⟨checked.terminal _ root ending (Nat.le_trans hit dominates),
      Nat.le_add_right _ _,.stop _⟩
  | @step x y z e tail ih =>
    obtain ⟨bound,_,row,h,_⟩ := S.survives ok old (.step e tail) hit
    have kept : S.Kept T x y := by
      -- The existential residual need not start with this particular edge.
      obtain ⟨tailBound,active,_⟩ := S.survives ok old tail hit
      have up := S.increment ok e
      have cap : S.score x ≤ S.cap x := ok.ceiling x S.full
      refine ⟨e,?_,active,?_⟩
      · unfold live
        omega
      · unfold useful
        omega
    have exactStep := S.exact_gain ok e
    have tailBound := (S.survives ok old tail hit).1
    obtain ⟨built,peak,link⟩ := checked.forward x y kept root (by omega)
    obtain ⟨back,score,path⟩ := ih ending hit built (by omega)
    obtain ⟨active,saved,gain⟩ := checked.backwards x y link back (by omega)
    exact ⟨active,by omega,.step ⟨saved,by omega⟩ path⟩

theorem projected_exclusion {K : Nat} (ok : S.Valid) (old : S.Bellman T)
    (checked : S.Verified D T K) {x z : X}
    (p : Path S.edge x z) (ending : D.cost z = K)
    (root : D.built x) (dominates : S.score x ≤ D.peak x)
    (none : ¬ Path (S.possible D T) x z) : S.score z < T := by
  apply Nat.lt_of_not_ge
  intro hit
  exact none (S.projected_path D ok old checked p ending hit root dominates).2.2

#print axioms difference
#print axioms projected_path
#print axioms projected_exclusion
end MarriageUpper.System
