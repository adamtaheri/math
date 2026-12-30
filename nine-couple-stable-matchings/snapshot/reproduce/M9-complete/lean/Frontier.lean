import UpperCut
import Size79
/- Pareto and packed-column preservation at an exact terminal cost.
   Research by OpenAI Codex, under the author’s direction.
   The finite data, the coverage of physical paths and exclusion of
   residual paths are explicit inputs. Use physical-prefix vertices. -/
namespace MarriageUpper.System
variable {X I : Type} (S : System X I)

structure Table (X I : Type) where
  cost : X → Nat
  active : X → Prop
  arc : X → X → Prop
  vector : X → (I → Nat) → Prop
  column : X → X → I → Nat

def image (x y : X) (u : I → Nat) (i : I) :=
  min (dot u (S.A x y i)) (S.U y i)

variable (D : Table X I)
def covered (x : X) := ∃ u, D.vector x u ∧ ∀ i, S.h x i ≤ u i

structure Checked (T L : Nat) : Prop where
  ends : ∀ z, D.cost z = L → T ≤ S.cap z → D.active z
  backward : ∀ x y, S.edge x y → D.active y → S.useful T x y →
      D.active x ∧ S.delta x y + S.G y ≤ S.G x
  images : ∀ x y, S.edge x y → D.active y → S.useful T x y →
      ∀ u, D.vector x u → T ≤ S.image x y u S.full + S.G y →
        D.arc x y ∧ (∀ i, S.image x y u i ≤ D.column x y i) ∧
          ∃ v, D.vector y v ∧ ∀ i, S.image x y u i ≤ v i

inductive Admits (T L : Nat) : X → X → List I → Prop where
  | endAt (z) (exactCost : D.cost z = L)
      (possible : ∃ u, D.vector z u ∧ T ≤ u S.full) :
      Admits T L z z [S.full]
  | extend {x y z row} (arc : D.arc x y)
      (packed : T ≤ dot (D.column x y) row)
      (possible : ∃ u, D.vector x u ∧ T ≤ dot u (pull (S.A x y) row))
      (tail : Admits T L y z row) :
      Admits T L x z (pull (S.A x y) row)

/-- If a profile hits the threshold at the specified exact cost, it passes
    the gain, Pareto-frontier, packed-column and pulled-row tests. -/
theorem necessary (valid : S.Valid) {T L : Nat} (ck : S.Checked D T L)
    {x z : X} (p : Path S.edge x z) (hz : D.cost z = L)
    (hit : T ≤ S.score z) :
    D.active x ∧ S.score z ≤ S.score x + S.G x ∧
      (S.covered D x → ∃ w, S.Admits D T L x z w ∧ dot (S.h x) w = S.score z) := by
  induction p with
  | stop z =>
    have top : T ≤ S.cap z := Nat.le_trans hit (valid.ceiling z S.full)
    refine ⟨ck.ends _ hz top, Nat.le_add_right _ _, ?_⟩
    rintro ⟨u, hu, le⟩
    exact ⟨[S.full], .endAt z hz ⟨u, hu, Nat.le_trans hit (le S.full)⟩, rfl⟩
  | @step x y z e _ ih =>
    obtain ⟨ay, by', tail⟩ := ih hz hit
    have b : S.score z ≤ S.score x + S.delta x y + S.G y :=
      Nat.le_trans by' (Nat.add_le_add (S.increment valid e) (Nat.le_refl _))
    have useful : S.useful T x y :=
      Nat.le_trans (Nat.le_trans hit b)
        (Nat.add_le_add (Nat.add_le_add (valid.ceiling x S.full) (Nat.le_refl _))
          (Nat.le_refl _))
    obtain ⟨ax, g⟩ := ck.backward x y e ay useful
    rw [Nat.add_assoc] at b
    refine ⟨ax, Nat.le_trans b (Nat.add_le_add (Nat.le_refl _) g), ?_⟩
    rintro ⟨u, hu, le⟩
    have bound (i : I) : S.h y i ≤ S.image x y u i := by
      unfold image
      rw [Nat.le_min]
      constructor
      · rw [valid.exactRows x y e i]
        exact dot_mono le _
      · exact valid.ceiling y i
    have room : T ≤ S.image x y u S.full + S.G y :=
      Nat.le_trans (Nat.le_trans hit by') (Nat.add_le_add (bound S.full) (Nat.le_refl _))
    obtain ⟨arc, column, v, hv, stronger⟩ := ck.images x y e ay useful u hu room
    obtain ⟨w, path, eq⟩ := tail ⟨v, hv, fun i => Nat.le_trans (bound i) (stronger i)⟩
    have packed : T ≤ dot (D.column x y) w :=
      Nat.le_trans (Nat.le_trans hit (Nat.le_of_eq eq.symm))
        (dot_mono (fun i => Nat.le_trans (bound i) (column i)) _)
    have eq' := (pull_exact (valid.exactRows x y e) w).trans eq
    have possible : T ≤ dot u (pull (S.A x y) w) :=
      Nat.le_trans (Nat.le_trans hit (Nat.le_of_eq eq'.symm)) (dot_mono le _)
    exact ⟨_, .extend arc packed ⟨u, hu, possible⟩ path, eq'⟩

open MarriageChain
theorem case79 {P : Profile 9} {C : Chain P} {E : Type}
    (events : Events C E) (pairs : Enumerates (HasPair P) 79)
    (valid : S.Valid) (ck : S.Checked D 421 70)
    {x z : X} (cost : Enumerates (Participation C) (D.cost z))
    (path : Path S.edge x z) (root : S.covered D x)
    (code : {A : E → Prop // Ideal events A} → Fin (S.score z))
    (unique : ∀ s t, code s = code t → s = t)
    (excluded : ∀ w, ¬ S.Admits D 421 70 x z w)
    {a : Nat} (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j) :
    a ≤ 420 := by
  have le := count_le (lattice P) events family good distinct code unique
  apply Nat.le_trans le
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨_, _, survives⟩ := S.necessary D valid ck path (cost79 C pairs cost) hit
  obtain ⟨w, passed, _⟩ := survives root
  exact excluded w passed

#print axioms necessary
#print axioms case79
end MarriageUpper.System
