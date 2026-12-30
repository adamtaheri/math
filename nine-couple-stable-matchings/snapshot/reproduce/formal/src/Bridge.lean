import Restrict
import Projection
import Exhaust
import Orbit
import Alloc
import ExactCut
/- A conditional end-to-end interface. Every external computation is
explicitly represented by a premise. No execution has been axiomatized. -/
namespace MarriageChain.Nine.Bridge
open Trace MarriageUpper
noncomputable section

/-- Pull back numerical tables along a chosen sequence of layers.
For a directed path, only the marked layer boundaries have to be linked.
Unqueried coordinates can be padded by their exact value. -/
structure Tables (W : Walk) where
  U : Nat → Layer.Mask → Nat
  G : Nat → Nat
  arc : Nat → Nat → Prop
  proper : ∀ i j, arc i j → (Layer.system W U G).edge i j
  path : MarriageUpper.Path arc 0 W.len
  ceiling : ∀ i X, Layer.values (moves W) i X ≤ U i X
  cost : Nat → Nat
  firstCut : ExactCut.Cut Nat (Nat × Nat)
  lifted : ExactCut.Lift Nat (Nat × Nat)
  secondCut : ExactCut.Cut Nat (Nat × Nat)

variable {W : Walk} {k : Nat} {X : Type}
def Tables.sys (T : Tables W) : System Nat Layer.Mask :=
  {Layer.system W T.U T.G with edge := T.arc}

theorem Tables.valid (T : Tables W) (legal : Legal W k) : T.sys.Valid := by
  have v := Layer.system_valid legal T.U T.G T.ceiling
  exact ⟨T.ceiling,fun i j e => v.exactRows _ _ (T.proper i j e),
    fun i j e => v.fullRow _ _ (T.proper i j e)⟩

abbrev Pair := Nat × Nat
def Tables.graph (T : Tables W) : ExactCut.Graph Nat Pair where
  src := Prod.fst
  dst := Prod.snd
  offered e := T.arc e.1 e.2
  cost := T.cost
  upper := T.sys.cap
  delta e := T.sys.delta e.1 e.2

structure Pruning (T : Tables W) (k : Nat) : Prop where
  first : ExactCut.Checked T.graph T.firstCut 421 k
  inserts : ExactCut.Inserts T.graph T.firstCut T.lifted 421
  second : ExactCut.Checked (ExactCut.projected T.graph T.lifted) T.secondCut 421 k
  goal : T.cost W.len = k
  built : T.lifted.built 0
  init : 1 ≤ T.lifted.peak 0
  increment : ∀ x y, T.arc x y → T.lifted.inc (x,y) = T.sys.increase x y

def retainedPath (T : Tables W) :=
  let Q := ExactCut.projected T.graph T.lifted
  ∃ es, ExactCut.Route Q (ExactCut.retain Q T.secondCut 421 (ExactCut.exact T.lifted))
    0 1 es W.len (score W)

theorem honest {T : Tables W} (h : Pruning T k) (legal : Legal W k)
    {i j : Nat} (steps : MarriageUpper.Path T.arc i j) (pos : 0 < T.sys.score i) :
    ∃ es, ExactCut.Route T.graph (ExactCut.exact T.lifted)
      i (T.sys.score i) es j (T.sys.score j) := by
  have valid := T.valid legal
  induction steps with
  | stop x => exact ⟨[],.stop x _ (T.ceiling x _)⟩
  | @step i j z e _ rest =>
    have eq := T.sys.exact_gain valid (x:=i) (y:=j) e
    obtain ⟨es,tail⟩ := rest (by omega)
    have good : ExactCut.exact T.lifted (i,j) (T.sys.score i) (T.sys.score j) := by
      unfold ExactCut.exact
      rw [h.increment _ _ e,eq]
    exact ⟨_,ExactCut.Route.step (i,j) e pos (T.ceiling i _)
      (T.sys.increment valid (x:=i) (y:=j) e) good tail⟩

theorem survives {T : Tables W} (h : Pruning T k) (legal : Legal W k)
    (hi : 421 ≤ score W) : retainedPath T := by
  obtain ⟨es,raw⟩ := honest h legal T.path (Nat.zero_lt_succ 0)
  exact ⟨es,(ExactCut.two_sweeps h.first h.inserts h.second raw h.goal hi h.built h.init).2.2⟩

/-- Rejection can be proved with any cover of reachable matrices for
the preceding word. The two orientations are interchangeable. -/
structure Decoder (D : Exhaust.Search X) where
  word : X → Port.Plan Wire
  grows : ∀ x y, y ∈ D.next x → ∃ q, word y = word x ++ q
  closed : ∀ x, D.blocked x = true → ∃ (T : Sets) (n : Nat) (R : Layout T)
      (A : RouteCover R n), word x = Trace.segment T 0 n ∧ ∀ B, ¬ A.members n B

variable {D : Exhaust.Search X}
def Decoder.wiring (R : Decoder D) : Exhaust.Wiring D where
  word := R.word
  grows := R.grows
  rejected := by
    intro x hx
    obtain ⟨_,_,_,A,e,h⟩ := R.closed x hx
    rw [e]
    exact A.reject h

def TreePath (D : Exhaust.Search X) (x z : X) :=
  MarriageUpper.Path (fun u v => v ∈ D.next u) x z

theorem reach (R : Decoder D) {x z : X} (p : TreePath D x z)
    (last : D.terminal z = true) (ok : Port.physical Port.start (R.word z)) :
    Exhaust.Reach D R.wiring x := by
  induction p with
  | stop => exact .stop _ last ok
  | step edge _ ih => exact .step _ _ edge (ih last ok)

/-- The graph generation premise supplies a numerical route to a *word*.
It need not supply any successful physical route or estimate scores. -/
def Generated (R : Decoder D) (x : X) (W : Walk) :=
  ∃ z S T, TreePath D x z ∧ D.terminal z = true ∧ R.word z = Trace.segment T 0 W.len ∧
    Shuffle (Trace.segment (moves W) 0 W.len) (Trace.segment S 0 W.len) ∧ Bundles S T W.len

/-- A numerical ceiling alone is enough at a small budget. At the
others require the two local sweeps and coverage by the pre-routing tree. -/
def Enough (R : Decoder D) (x : X) (k : Nat) :=
  ∀ V B, Legal V k → Layered (Trace.segment (moves V) 0 V.len) B →
    ∃ T : Tables V, T.U V.len Layer.universeMask ≤ 420 ∨
      (Pruning T k ∧ (retainedPath T → Generated R x V))

theorem walk_bound (R : Decoder D) (x : X) {head : List Nat} {jobs : List (List Nat)}
    (num : Enough R x k) (pass : Exhaust.check D x head jobs = true) :
    WalkBound k 420 := by
  apply Exhaust.bound R.wiring _ pass
  intro A legal hi
  obtain ⟨V,B,hv,_,_,lay,_,eq⟩ := layered_walk legal
  obtain ⟨T,cut⟩ := num V B hv lay
  rw [← eq] at hi
  rcases cut with low | ⟨certificate,gen⟩
  · have dom : score V ≤ T.U V.len Layer.universeMask := T.ceiling V.len Layer.universeMask
    omega
  obtain ⟨z,S,L,path,goal,word,sh,eq'⟩ := gen (survives certificate hv hi)
  apply reach R path goal
  rw [word]
  exact physical_of_bundles hv sh eq'

/-- Use only the ceiling in the easy cases. -/
def Solved (k : Nat) :=
  (∀ V B, Legal V k → Layered (Trace.segment (moves V) 0 V.len) B →
    ∃ T : Tables V, T.U V.len Layer.universeMask ≤ 420) ∨
  ∃ (D : Exhaust.Search Nat) (R : Decoder D) (x : Nat) (head : List Nat) (jobs : List (List Nat)),
    Enough R x k ∧ Exhaust.check D x head jobs = true

theorem conditional (cert : ∀ t ≤ 72, Solved t) : IsMaximum 420 := by
  have one (t) (lt : t ≤ 72) : WalkBound t 420 := by
    rcases cert t lt with low | ⟨_,R,x,_,_,h,p⟩
    · intro A legal
      obtain ⟨V,B,hv,_,_,lay,_,eq⟩ := layered_walk legal
      obtain ⟨T,b⟩ := low V B hv lay
      rw [← eq]
      exact Nat.le_trans (T.ceiling V.len Layer.universeMask) b
    · exact walk_bound R x h p
  exact exact_if_checked (fun t ht => one t (by omega)) (one _ (by omega)) (one _ (by omega))

#print axioms Tables.valid
#print axioms honest
#print axioms survives
#print axioms walk_bound
#print axioms conditional
end
end MarriageChain.Nine.Bridge
