import Maximum
import Port
/- A zero tag records a boundary obligation. Each positive tag must equal
   one plus the complete arity generated independently of the tags. -/
namespace Exhaust
open MarriageChain MarriageChain.Nine

structure Search (X : Type) where
  next : X → List X
  terminal : X → Bool
  blocked : X → Bool

variable {X : Type} (D : Search X)

def read : List Nat → List X → Option (List X)
  | [], [] => some []
  | [], _::_ => none
  | _::_, [] => none
  | 0::w, x::xs => (read w xs).map (x :: ·)
  | (k+1)::w, x::xs =>
     if D.terminal x = false ∧ (D.next x).length = k then
       read w (D.next x ++ xs)
     else none

def job (x : X) (w : List Nat) : Bool :=
  match read D w [x] with
  | none => false
  | some left => left.all D.blocked

def bundle : List X → List (List Nat) → Bool
  | [], [] => true
  | x::xs, w::ws => job D x w && bundle xs ws
  | _,_ => false

def check (x : X) (head : List Nat) (jobs : List (List Nat)) : Bool :=
  match read D head [x] with
  | none => false
  | some roots => bundle D roots jobs

structure Valid (wins : X → Prop) : Prop where
  child : ∀ x, wins x → D.terminal x = false → ∃ y ∈ D.next x, wins y
  closed : ∀ x, D.blocked x = true → ¬ wins x

variable {D} {wins : X → Prop}

theorem boundary (ok : Valid D wins) {w : List Nat} {pending out : List X}
    (pass : read D w pending = some out) (existsWin : ∃ x ∈ pending, wins x) :
    ∃ y ∈ out, wins y := by
  induction w generalizing pending out with
  | nil => cases pending <;> simp [read] at pass existsWin
  | cons k w ih =>
    cases pending with
    | nil => simp at existsWin
    | cons x xs =>
      cases k with
      | zero =>
        simp only [read] at pass
        cases h : read D w xs with
        | none => simp [h] at pass
        | some tail =>
          simp only [h, Option.map_some, Option.some.injEq] at pass
          subst out
          obtain ⟨a,ha,wa⟩ := existsWin
          rcases List.mem_cons.mp ha with e | t
          · exact ⟨a,List.mem_cons.mpr (.inl e),wa⟩
          · obtain ⟨b,hb,wb⟩ := ih h ⟨a,t,wa⟩
            exact ⟨b,List.mem_cons.mpr (.inr hb),wb⟩
      | succ k =>
        rw [read] at pass
        split at pass
        · rename_i hc
          apply ih pass
          obtain ⟨a,ha,wa⟩ := existsWin
          rcases List.mem_cons.mp ha with e | t
          · subst a
            obtain ⟨b,hb,wb⟩ := ok.child x wa hc.1
            exact ⟨b,List.mem_append.mpr (.inl hb),wb⟩
          · exact ⟨a,List.mem_append.mpr (.inr t),wa⟩
        · contradiction

theorem job_sound (ok : Valid D wins) {x : X} {w : List Nat} (p : job D x w = true) :
    ¬ wins x := by
  intro hit
  unfold job at p
  cases h : read D w [x] with
  | none => simp [h] at p
  | some left =>
    simp only [h,List.all_eq_true] at p
    obtain ⟨y,mem,good⟩ := boundary ok h ⟨x,by simp,hit⟩
    exact ok.closed y (p y mem) good

theorem roster {xs : List X} {ws : List (List Nat)} (p : bundle D xs ws = true) :
    xs.length = ws.length ∧ ∀ i : Nat, ∀ x, xs[i]? = some x →
      ∃ w, ws[i]? = some w ∧ job D x w = true := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [bundle] at *
  | cons x xs ih =>
    cases ws with
    | nil => simp [bundle] at p
    | cons w ws =>
      simp only [bundle, Bool.and_eq_true] at p
      obtain ⟨len,atI⟩ := ih p.2
      refine ⟨by simp [len],?_⟩
      intro i y h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst y
        exact ⟨w,rfl,p.1⟩
      | succ i => simpa using atI i y h

theorem sound (ok : Valid D wins) {x : X} {head : List Nat} {jobs : List (List Nat)}
    (p : check D x head jobs = true) : ¬ wins x := by
  intro hit
  unfold check at p
  cases h : read D head [x] with
  | none => simp [h] at p
  | some xs =>
    simp only [h] at p
    obtain ⟨z,mem,win⟩ := boundary ok h ⟨x,by simp,hit⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨w,_,pass⟩ := (roster p).2 i z hi
    exact job_sound ok pass win

theorem earlier {a b : Port.Plan (Fin 9)} {B : Port.Mat (Fin 9)}
    (h : Port.success B (a ++ b)) : Port.success B a := by
  induction a generalizing B with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨g,ha,hl,hg⟩ := h
    exact ⟨g,ha,hl,ih hg⟩

/-- Successive nodes keep earlier gates. The terminal condition uses
actual routing of couples, without approximate numerical counts. -/
structure Wiring (D : Search X) where
  word : X → Port.Plan (Fin 9)
  grows : ∀ x y, y ∈ D.next x → ∃ q, word y = word x ++ q
  rejected : ∀ x, D.blocked x = true → ¬ Port.physical Port.start (word x)

inductive Reach (D : Search X) (W : Wiring D) : X → Prop where
  | stop (x : X) : D.terminal x = true → Port.physical Port.start (W.word x) → Reach D W x
  | step (x y : X) : y ∈ D.next x → Reach D W y → Reach D W x

theorem feasible {W : Wiring D} {x : X} (p : Reach D W x) :
    Port.physical Port.start (W.word x) := by
  induction p with
  | stop _ _ h => exact h
  | step x y link _ ih =>
    obtain ⟨q,e⟩ := W.grows x y link
    apply (Port.from_empty _).mpr
    rw [Port.from_empty,e] at ih
    exact earlier ih

theorem routed (W : Wiring D) : Valid D (Reach D W) where
  child x h nt := by
    cases h with
    | stop _ t _ => simp [nt] at t
    | step _ y e r => exact ⟨y,e,r⟩
  closed x h r := W.rejected x h (feasible r)

/-- Adequacy of the numerical graph, correctness of blocked-prefix
tests and the actual check are premises. -/
theorem bound (W : Wiring D) {x : X} {head : List Nat} {jobs : List (List Nat)} {t : Nat}
    (capture : ∀ A, Legal A t → 421 ≤ score A → Reach D W x)
    (p : check D x head jobs = true) : WalkBound t 420 := by
  intro A legal
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hi => sound (routed W) p (capture A legal hi)))

#print axioms boundary
#print axioms roster
#print axioms sound
#print axioms bound
end Exhaust
