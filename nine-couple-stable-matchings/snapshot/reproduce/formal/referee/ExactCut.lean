import Init

/-!
Exact terminal-cost pruning on a directed multigraph.
Prepared using OpenAI Codex under the author’s direction.

A live flag is separate from the numerical gain. In particular, a nonterminal
with high upper value but no viable continuation may be dead. Vertices can be
merged graph cells. The true score is carried by a walk, and can differ for
different arrivals at the same vertex. No incoming-edge test is required for
a dead destination.

This is an abstract conditional coverage lemma. It does not verify a table,
a C++ implementation, a numerical exhaustion or M(9) by itself.
-/

namespace ExactCut

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  offered : E → Prop
  cost : V → Nat
  upper : V → Nat
  delta : E → Nat

structure Cut (V E : Type) where
  live : V → Prop
  gain : V → Nat
  kept : E → Prop

variable {V E : Type}

/-- A concrete walk supplies a positive score at each nonterminal,
    bounded by its cell's ceiling. Each step's increase is at most delta.
    The edge type distinguishes parallel edges, including different operators.
    The route labels record the actual departure scores at every edge. A guard
    can express earlier pruning passes or exact arithmetic on those scores. -/
inductive Route (G : Graph V E) (guard : E → Nat → Nat → Prop) :
    V → Nat → List (E × Nat) → V → Nat → Prop where
  | stop (z : V) (b : Nat) (ub : b ≤ G.upper z) :
      Route G guard z b [] z b
  | step (e : E) {a b c : Nat} {tail : List (E × Nat)} {z : V}
      (avail : G.offered e) (pos : 0 < a) (ub : a ≤ G.upper (G.src e)) (inc : b ≤ a + G.delta e)
      (admit : guard e a b) (rest : Route G guard (G.dst e) b tail z c) :
      Route G guard (G.src e) a ((e,a) :: tail) z c

/-- Terminal and incoming-edge conditions. The predecessor test only needs
    sources whose upper value is positive and destinations explicitly live.
    This is the mathematical form of the conditions in cutproof.cpp. -/
structure Checked (G : Graph V E) (D : Cut V E) (T K : Nat) : Prop where
  terminal : ∀ z, G.cost z = K → T ≤ G.upper z → D.live z
  incoming : ∀ e, G.offered e → 0 < G.upper (G.src e) → D.live (G.dst e) →
    T ≤ G.upper (G.src e) + G.delta e + D.gain (G.dst e) →
    D.live (G.src e) ∧ D.kept e ∧ G.delta e + D.gain (G.dst e) ≤ D.gain (G.src e)

def retain (G : Graph V E) (D : Cut V E) (T : Nat) (guard : E → Nat → Nat → Prop)
    (e : E) (a b : Nat) : Prop :=
  guard e a b ∧ D.kept e ∧ D.live (G.src e) ∧ D.live (G.dst e) ∧
    T ≤ a + G.delta e + D.gain (G.dst e)

variable {G : Graph V E} {D : Cut V E} {guard : E → Nat → Nat → Prop}
  {T K a c : Nat} {x z : V} {es : List (E × Nat)}

/-- The very same edge sequence survives, including the test using its own
    prefix score at each step. A maximum over unrelated prefixes is harmless. -/
theorem survives (ok : Checked G D T K) (p : Route G guard x a es z c)
    (terminal : G.cost z = K) (hit : T ≤ c) :
    D.live x ∧ c ≤ a + D.gain x ∧ Route G (retain G D T guard) x a es z c := by
  induction p with
  | stop z b ub =>
      exact ⟨ok.terminal z terminal (Nat.le_trans hit ub), Nat.le_add_right _ _, .stop z b ub⟩
  | step e avail pos ub inc admit rest ih =>
      obtain ⟨live, tailBound, saved⟩ := ih terminal hit
      have enough : T ≤ _ + G.delta e + D.gain (G.dst e) :=
        Nat.le_trans (Nat.le_trans hit tailBound) (Nat.add_le_add_right inc _)
      obtain ⟨here, kept, gain⟩ := ok.incoming e avail (Nat.lt_of_lt_of_le pos ub) live
        (Nat.le_trans enough (Nat.add_le_add_right (Nat.add_le_add_right ub _) _))
      have high := Nat.le_trans tailBound (Nat.add_le_add_right inc (D.gain (G.dst e)))
      have bound := Nat.le_trans high
        (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _)) (Nat.add_le_add_left gain _))
      exact ⟨here, bound, .step e avail pos ub inc ⟨admit, kept, here, live, enough⟩ saved⟩

/-- No accepted route to the required cost and threshold from the root
    implies the same exclusion before the cut. -/
theorem exclusion (ok : Checked G D T K)
    (none : ∀ es z c, G.cost z = K → T ≤ c →
      ¬ Route G (retain G D T guard) x a es z c)
    (p : Route G guard x a es z c) (terminal : G.cost z = K) : c < T := by
  apply Nat.lt_of_not_ge
  intro hit
  exact none es z c terminal hit (survives ok p terminal hit).2.2

/- The exact-cut graph can feed a second graph of projected tuples.
   Pull labels back to concrete prefixes for this use. A projected peak
   can come from any one of several prefixes sharing a tuple. -/
structure Lift (V E : Type) where
  built : V → Prop
  peak : V → Nat
  link : E → Prop
  inc : E → Nat

def projected (G : Graph V E) (L : Lift V E) : Graph V E :=
  { G with upper := L.peak, offered := L.link, delta := L.inc }

/-- Forward insertion obligations, only on a retained arc whose estimated
    score can achieve the target. -/
def Inserts (G : Graph V E) (D : Cut V E) (L : Lift V E) (T : Nat) :=
  ∀ e, G.offered e → D.kept e → L.built (G.src e) →
    T ≤ L.peak (G.src e) + L.inc e + D.gain (G.dst e) →
    L.built (G.dst e) ∧ L.peak (G.src e) + L.inc e ≤ L.peak (G.dst e) ∧ L.link e

def exact (L : Lift V E) (e : E) (a b : Nat) := b = a + L.inc e

variable {L : Lift V E}

theorem lift_route (ok : Checked G D T K) (ins : Inserts G D L T)
    (p : Route G (exact L) x a es z c) (terminal : G.cost z = K) (hit : T ≤ c)
    (start : L.built x) (peak : a ≤ L.peak x) :
    L.built z ∧ Route (projected G L) (exact L) x a es z c := by
  induction p with
  | stop z b ub =>
      exact ⟨start, .stop z b peak⟩
  | @step e a b c tail z avail pos ub inc admit rest ih =>
      obtain ⟨live, bound, _⟩ := survives ok rest terminal hit
      have hit' := Nat.le_trans hit bound
      have old := Nat.le_trans hit' (Nat.add_le_add_right
        (Nat.le_trans inc (Nat.add_le_add_right ub (G.delta e))) (D.gain (G.dst e)))
      have kept := (ok.incoming e avail (Nat.lt_of_lt_of_le pos ub) live old).2.1
      have eq : b = a + L.inc e := admit
      have post := Nat.le_trans (Nat.le_of_eq eq) (Nat.add_le_add_right peak (L.inc e))
      obtain ⟨built, high, link⟩ := ins e avail kept start
        (Nat.le_trans hit' (Nat.add_le_add_right post _))
      obtain ⟨finish, next⟩ := ih terminal hit built (Nat.le_trans post high)
      exact ⟨finish, .step e link pos peak (Nat.le_of_eq eq) admit next⟩

/-- Composition with the projected backward sweep. The retained route
    has the original operator labels, intermediate scores and final score. -/
theorem two_sweeps {B : Cut V E} (ok : Checked G D T K) (ins : Inserts G D L T)
    (sweep : Checked (projected G L) B T K)
    (p : Route G (exact L) x a es z c) (terminal : G.cost z = K) (hit : T ≤ c)
    (start : L.built x) (peak : a ≤ L.peak x) :
    B.live x ∧ c ≤ a + B.gain x ∧
      Route (projected G L) (retain (projected G L) B T (exact L)) x a es z c := by
  have q := (lift_route ok ins p terminal hit start peak).2
  exact survives sweep q terminal hit

#print axioms survives
#print axioms exclusion
#print axioms lift_route
#print axioms two_sweeps

end ExactCut
