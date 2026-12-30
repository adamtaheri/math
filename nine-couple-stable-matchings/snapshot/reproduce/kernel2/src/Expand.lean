import Semantic

/-!
Turn the *unallocated* numerical multigraph into an occurrence search.
No prefix symmetry is used. There is no table of asserted child gates.
The input for each edge is the row and column sizes, the marked count
and the incidence list, together with the numerical destination and increment.
-/
namespace MarriageChain.Nine.Expand
open Engine Link Semantic Bridge
structure Op where
  src : List Nat
  dst : List Nat
  count : Nat
  pairs : List Alloc.Edge

def margin (xs : List Nat) (i : Alloc.Slot) : Nat := xs[i.val]?.getD 0
abbrev Loaded := List Alloc.Entry
def fits (o : Op) := Alloc.Fits o.pairs (margin o.src) (margin o.dst)
def loads (o : Op) := Alloc.enum o.pairs (margin o.src) (margin o.dst)

/-- Assign consecutive old wires in edge-list order. All idle and marked
groups remain in the output for the next layer. -/
def column (j : Alloc.Slot) (p : Word) : Loaded → List (Fin 9)
  | [] => []
  | ((u,v),k) :: l =>
    let supply := p[u.val]?.getD []
    let rest := column j (p.set u.val (supply.drop k)) l
    if j == v then supply.take k ++ rest else rest

def layout (p : Word) (l : Loaded) : Word :=
  (List.finRange 8).map fun j => column j p l

structure Transition where
  dest : Nat
  delta : Nat
  op : Op
structure Row where
  final : Bool
  gain : Nat
  next : List Transition

def branch (p : Word) (a : Transition) (l : Loaded) : Edge :=
  let q := layout p l
  ⟨a.dest, a.delta, q.take a.op.count, q⟩

def unpack (r : Row) : Node :=
  ⟨r.final,r.gain, fun p => r.next.flatMap fun a => (loads a.op).map (branch p a)⟩

theorem branches (r : Row) (p : Word) (e : Edge) :
    e ∈ (unpack r).out p ↔ ∃ a ∈ r.next, ∃ l, fits a.op l ∧ branch p a l = e := by
  simp only [unpack,List.mem_flatMap,List.mem_map,loads,fits,Alloc.complete]

def graph (rs : List Row) : Graph := rs.map unpack
theorem fetch {rs : List Row} {i : Nat} {r : Row} (h : rs[i]? = some r) :
    atId (graph rs) i = unpack r := by simp [atId,graph,h]

/-- A numerical step and a positive allocation suffice for offering a
branch. In particular the statement does not require a supplied wiring
list or a prefiltered symmetry assertion. -/
theorem offered {rs : List Row} {i : Nat} {r : Row} {a : Transition} {l : Loaded}
    (h : rs[i]? = some r) (mem : a ∈ r.next) (ok : fits a.op l) (p : Word) :
    branch p a l ∈ (atId (graph rs) i).out p := by
  rw [fetch h,branches]
  exact ⟨a,mem,l,ok,rfl⟩

#print axioms branches
#print axioms offered
end MarriageChain.Nine.Expand

namespace MarriageChain.Nine.Expand
open Engine Link Semantic Bridge Trace

/-- A path witness uses only raw transition membership, arithmetic and
a positive load with the required margins. No membership tests against
a generated list of allocations, ordered children or tapes are premises. -/
inductive Itinerary (rs : List Row) (W : Walk) : State → Prop where
  | last (q : State) (r : Row) (endAt : rs[q.id]? = some r) (goal : r.final = true)
      (same : ∃ S L, Shuffle (Trace.segment (moves W) 0 W.len) (Trace.segment S 0 W.len) ∧
        Bundles S L W.len ∧ plan q.word = Trace.segment L 0 W.len) : Itinerary rs W q
  | step (q : State) (r d : Row) (a : Transition) (l : Loaded)
      (src : rs[q.id]? = some r) (dst : rs[a.dest]? = some d)
      (arc : a ∈ r.next) (allocation : fits a.op l) (high : 421 ≤ q.score + a.delta + d.gain)
      (tail : Itinerary rs W (push q (branch q.ports a l))) : Itinerary rs W q

theorem reach {rs : List Row} {W : Walk} {q : State} {k : Nat}
    (ok : Legal W k) (path : Itinerary rs W q) :
    Exhaust.Reach (run (graph rs) test) (wiring (graph rs) test) q := by
  induction path with
  | last q r whereAt goal same =>
    obtain ⟨S,L,perm,bu,word⟩ := same
    apply Exhaust.Reach.stop
    · change (atId (graph rs) q.id).goal = true
      rw [fetch whereAt]; exact goal
    · change Port.physical Port.start (plan q.word)
      rw [word]
      exact physical_of_bundles ok perm bu
  | step q r d a l src dst mem pos high _ ih =>
    refine .step _ _ ?_ ih
    apply List.mem_map.mpr
    refine ⟨_,List.mem_filter.mpr ⟨offered src mem pos _,decide_eq_true ?_⟩,rfl⟩
    change 421 ≤ q.score + a.delta + (atId (graph rs) a.dest).gain
    rw [fetch dst]
    exact high

def Located (rs : List Row) (k : Nat) :=
  ∀ W B, Legal W k → Layered (Trace.segment (moves W) 0 W.len) B →
    421 ≤ score W → Itinerary rs W root

theorem limit {rs : List Row} {k : Nat} {head : List Nat} {jobs : List (List Nat)}
    (located : Located rs k) (ok : verify ⟨graph rs,head,jobs⟩ = true) :
    WalkBound k 420 := by
  apply Exhaust.bound (wiring (graph rs) test) _ ok
  intro V v hi
  obtain ⟨W,B,legal,_,_,lay,_,eq⟩ := layered_walk v
  rw [← eq] at hi
  exact reach legal (located W B legal lay hi)

#print axioms reach
#print axioms limit
end MarriageChain.Nine.Expand
