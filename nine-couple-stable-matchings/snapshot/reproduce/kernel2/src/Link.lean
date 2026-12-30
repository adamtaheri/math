import Caps

/-!
Embedding the numerically surviving walk into an ordered occurrence graph.
Only direct edges, the initial record and the endpoint layout need be
identified. The endpoint can be an artificial frontier at a prefix.
All pruning tests for the *individual* score are derived in Lean.
-/
namespace MarriageChain.Nine.Link
open Bridge Engine Trace MarriageUpper
noncomputable section

variable {W : Walk} {k : Nat} {F : Caps.Limit} {s : Caps.Size} {g : Graph}

structure Data (R : Caps.Rows W s F) where
  arc : Nat → Nat → Prop
  proper : ∀ i j, arc i j → i < j ∧ j ≤ W.len ∧ Layer.Separate (moves W) i (j-i)
  path : MarriageUpper.Path arc 0 W.len
  cost : Nat → Nat
  firstCut : ExactCut.Cut Nat (Nat × Nat)
  lifted : ExactCut.Lift Nat (Nat × Nat)
  secondCut : ExactCut.Cut Nat (Nat × Nat)

variable {R : Caps.Rows W s F}
def Data.table (d : Data R) (sm : Caps.Small s F) (ok : Legal W k) : Tables W where
  U := R.padded
  G := d.firstCut.gain
  arc := d.arc
  proper := d.proper
  path := d.path
  ceiling := Caps.ceiling sm ok R
  cost := d.cost
  firstCut := d.firstCut
  lifted := d.lifted
  secondCut := d.secondCut

/-- A local verification interface. The assertions here involve *no*
descendant traversal or routing search. Different histories can choose
different embeddings, even different representatives of an orbit. -/
structure MapTo (T : Tables W) (g : Graph) where
  id : Nat → Nat
  word : Nat → Word
  ports : Nat → Word
  start : ports 0 = origin
  initial : id 0 = 0
  none : word 0 = []
  offer : ∀ e, T.lifted.link e → (atId g (id e.1)).goal = false → T.secondCut.kept e →
    T.secondCut.live e.1 → T.secondCut.live e.2 →
    ∃ y ∈ (atId g (id e.1)).out (ports e.1),
      y.dst = id e.2 ∧ y.inc = T.lifted.inc e ∧
      T.secondCut.gain e.2 ≤ (atId g y.dst).gain ∧ word e.1 ++ y.gates = word e.2 ∧
      y.ports = ports e.2
  last : (atId g (id W.len)).goal = true
  layout : ∀ i, (atId g (id i)).goal = true → ∃ S L rest,
    Shuffle (Trace.segment (moves W) 0 W.len) (Trace.segment S 0 W.len) ∧
    Bundles S L W.len ∧ Trace.segment L 0 W.len = plan (word i) ++ rest

variable {T : Tables W}
def MapTo.st (m : MapTo T g) (i a : Nat) : State := ⟨m.id i,a,m.word i,m.ports i⟩

theorem MapTo.step (m : MapTo T g) (e : Bridge.Pair) {a b : Nat}
    (link : T.lifted.link e) (nt : (atId g (m.id e.1)).goal = false)
    (admit : ExactCut.retain (ExactCut.projected T.graph T.lifted)
      T.secondCut 421 (ExactCut.exact T.lifted) e a b) :
    m.st e.2 b ∈ children g (m.st e.1 a) := by
  obtain ⟨eq,keep,src,dst,sum⟩ := admit
  obtain ⟨y,mem,ey,dy,gain,w,layout⟩ := m.offer e link nt keep src dst
  change b = a + T.lifted.inc e at eq
  change 421 ≤ a + T.lifted.inc e + T.secondCut.gain e.2 at sum
  apply List.mem_map.mpr
  refine ⟨y,List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩,?_⟩
  · change 421 ≤ a + y.inc + (atId g y.dst).gain
    rw [dy]
    exact Nat.le_trans sum (Nat.add_le_add_left gain _)
  simp only [push,MapTo.st,ey,dy,w,eq,layout]

theorem MapTo.finish (m : MapTo T g) (legal : Legal W k) (test : Test)
    (i a : Nat) (last : (atId g (m.id i)).goal = true) :
    Exhaust.Reach (run g test) (wiring g test) (m.st i a) := by
  apply Exhaust.Reach.stop _ last
  obtain ⟨S,L,rest,sh,bu,endAt⟩ := m.layout i last
  have routed := (Port.from_empty _).mp (physical_of_bundles legal sh bu)
  rw [endAt] at routed
  exact (Port.from_empty _).mpr (Exhaust.earlier routed)

theorem MapTo.follow (m : MapTo T g) (legal : Legal W k) (test : Test)
    {es z c i a}
    (path : ExactCut.Route (ExactCut.projected T.graph T.lifted)
      (ExactCut.retain (ExactCut.projected T.graph T.lifted)
        T.secondCut 421 (ExactCut.exact T.lifted)) i a es z c)
    (endAt : z = W.len) :
    Exhaust.Reach (run g test) (wiring g test) (m.st i a) := by
  induction path with
  | stop z b _ =>
    subst z
    exact m.finish legal test _ _ m.last
  | @step e a b c tail z link _ _ _ good _ ih =>
    cases h : (atId g (m.id e.1)).goal with
    | true => exact m.finish legal test _ _ h
    | false => exact .step _ _ (m.step e link h good) (ih endAt)

theorem MapTo.hit (m : MapTo T g) (legal : Legal W k) (test : Test)
    (prune : Pruning T k) (high : 421 ≤ score W) :
    Exhaust.Reach (run g test) (wiring g test) root := by
  obtain ⟨_,path⟩ := Bridge.survives prune legal high
  have eq : m.st 0 1 = root := by simp [MapTo.st,root,m.initial,m.none,m.start]
  rw [← eq]
  exact m.follow legal test path rfl

structure Tape where
  graph : Graph
  head : List Nat
  jobs : List (List Nat)

def Covers (t : Tape) (k : Nat) (sm : Caps.Small s F) :=
  ∀ W B, (ok : Legal W k) → Layered (Trace.segment (moves W) 0 W.len) B →
    ∃ R : Caps.Rows W s F, R.U W.len Layer.universeMask ≤ 420 ∨
      ∃ d : Data R, Pruning (d.table sm ok) k ∧
        (Bridge.retainedPath (d.table sm ok) → Nonempty (MapTo (d.table sm ok) t.graph))

theorem bound (sm : Caps.Small s F) {t : Tape} (cv : Covers t k sm) (test : Test)
    (pass : Engine.check t.graph test t.head t.jobs = true) : WalkBound k 420 := by
  apply Exhaust.bound (wiring t.graph test) _ pass
  intro V hv hi
  obtain ⟨W,B,ok,_,_,lay,_,eq⟩ := layered_walk hv
  rw [← eq] at hi
  obtain ⟨R,low|⟨_,prune,gen⟩⟩ := cv W B ok lay
  · have h := Caps.low sm ok R low
    omega
  obtain ⟨m⟩ := gen (Bridge.survives prune ok hi)
  exact m.hit ok test prune hi

#print axioms MapTo.step
#print axioms MapTo.finish
#print axioms MapTo.follow
#print axioms MapTo.hit
#print axioms bound

end
end MarriageChain.Nine.Link
