import Bridge

/-!
A semantic checker for untrusted occurrence records. OpenAI Codex, M(9).
Rows list the proposed children after wiring and orbit selection but *before*
the individual-score test. A record id can encode port order, prefix symmetry
data and occurrence-specific information in addition to the numerical vertex.
The same id may also be reused. Correct coverage must be proved separately.
-/
namespace Engine
abbrev Word := List (List (Fin 9))
def plan (w : Word) : Port.Plan (Fin 9) := w.map (fun l i => i ∈ l)

structure Test where
  reject : Word → Bool
  sound : ∀ w, reject w = true → ¬ Port.physical Port.start (plan w)

structure Edge where
  dst : Nat
  inc : Nat
  gates : Word
  ports : Word

structure Node where
  goal : Bool
  gain : Nat
  out : Word → List Edge

abbrev Graph := List Node
def atId (g : Graph) (i : Nat) : Node := g[i]?.getD ⟨true,0,fun _ => []⟩
structure State where
  id : Nat
  score : Nat
  word : Word
  ports : Word

def origin : Word := [List.finRange 9]
def root : State := ⟨0,1,[],origin⟩
def push (s : State) (e : Edge) : State := ⟨e.dst,s.score + e.inc,s.word ++ e.gates,e.ports⟩
def children (g : Graph) (s : State) : List State :=
  (((atId g s.id).out s.ports).filter (fun e =>
    decide (421 ≤ s.score + e.inc + (atId g e.dst).gain))).map (push s)

def run (g : Graph) (t : Test) : Exhaust.Search State where
  next := children g
  blocked s := t.reject s.word
  terminal s := (atId g s.id).goal

def wiring (g : Graph) (t : Test) : Exhaust.Wiring (run g t) where
  word s := plan s.word
  grows s y mem := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨plan e.gates, List.map_append⟩
  rejected s := t.sound s.word

def check (g : Graph) (t : Test) (head : List Nat) (jobs : List (List Nat)) :=
  Exhaust.check (run g t) root head jobs

theorem safe {g : Graph} {t : Test} {head : List Nat} {jobs : List (List Nat)}
    (ok : check g t head jobs = true) :
    ¬ Exhaust.Reach (run g t) (wiring g t) root :=
  Exhaust.sound (Exhaust.routed (wiring g t)) ok

#print axioms wiring
#print axioms safe
end Engine
