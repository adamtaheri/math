import Exhaust

namespace Exhaust.Shape
open Exhaust
/- pending nodes plus one, with zero as permanent error -/
def step (s a : Nat) : Nat := if s ≤ 1 then 0 else s - 1 + (a - 1)
def shape (t : List Nat) : Prop := t.foldl step 2 = 1

/-- The counter is exactly the stack length plus one on successful reads. -/
theorem read_stack {X : Type} {D : Search X} {t : List Nat} {pending out : List X}
    (pass : read D t pending = some out) :
    t.foldl step (pending.length+1) = 1 ∧ out.length = t.count 0 := by
  induction t generalizing pending out with
  | nil => cases pending <;> simp [read] at pass <;> simp [← pass]
  | cons a t ih =>
    cases pending with
    | nil => simp [read] at pass
    | cons x xs =>
      cases a with
      | zero =>
        rw [read] at pass
        cases h : read D t xs with
        | none => simp [h] at pass
        | some tail =>
          simp only [h,Option.map_some,Option.some.injEq] at pass
          subst out
          obtain ⟨e,q⟩ := ih h
          simp [step,e,q]
      | succ a =>
        rw [read] at pass
        split at pass
        · rename_i c
          obtain ⟨e,q⟩ := ih pass
          simp only [List.length_append,c.2] at e
          rw [List.foldl_cons]
          refine ⟨?_,by simp [q]⟩
          rw [show step ((x::xs).length+1) (a+1) = a+xs.length+1 by
            simp [step]; omega]
          exact e
        · contradiction

/-- Exact pending-stack discipline, also sufficient for abstract tree shape. -/
inductive Complete : Nat → List Nat → Prop
 | nil : Complete 0 []
 | more {p a : Nat} {t : List Nat} :
     Complete (p + (a-1)) t → Complete (p+1) (a::t)

theorem stuck (t : List Nat) : t.foldl step 0 = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih => simpa [step] using ih

theorem exact (p : Nat) (t : List Nat) :
    t.foldl step (p+1) = 1 ↔ Complete p t := by
  constructor
  · induction t generalizing p with
    | nil => simp; rintro rfl; exact .nil
    | cons a t ih =>
      rw [List.foldl_cons]
      cases p with
      | zero => simp [step,stuck]
      | succ p =>
        intro h
        apply Complete.more
        apply ih
        rwa [show p + (a-1) + 1 = step (p+1+1) a by simp [step];omega]
  · intro h
    induction h with
    | nil => rfl
    | @more p a t _ ih =>
      rw [List.foldl_cons,show step (p+1+1) a = p + (a-1) + 1 by simp [step];omega]
      exact ih

theorem zeros (n s : Nat) : (List.replicate n 0).foldl step s = s-n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    unfold step
    split <;> omega

/-- A run is a count of zeros and then a single positive arity tag.
Pair encoding uses 16 bits per number in the split forest. -/
def zeroes (x : Nat) := x % 65536
def arity (x : Nat) := x / 65536 % 65536
def piece (x : Nat) := List.replicate (zeroes x) 0 ++ [arity x+1]
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => piece x ++ unpack n (x / 4294967296)

def run : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,s,z => (s,z)
  | n+1,x,s,z => run n (x/4294967296) (step (s-zeroes x) (arity x+1)) (z+zeroes x)

theorem computes (n x s z : Nat) :
    run n x s z = ((unpack n x).foldl step s, z+(unpack n x).count 0) := by
  induction n generalizing x s z with
  | zero => simp [run,unpack]
  | succ n ih =>
    rw [run,ih,unpack]
    simp [piece,List.foldl_append,zeros,List.count_append,Nat.add_assoc]

def join : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [],s,z => (s,z)
  | (n,x)::l,s,z => let q := run n x s z; join l q.1 q.2

def words (l : List (Nat × Nat)) (endzeros : Nat) :=
  l.flatMap (fun p => unpack p.1 p.2) ++ List.replicate endzeros 0

theorem joined (l : List (Nat × Nat)) (s z t : Nat) :
    ((join l s z).1 - t, (join l s z).2 + t) =
      ((words l t).foldl step s,z+(words l t).count 0) := by
  induction l generalizing s z with
  | nil => simp [words,join,zeros]
  | cons p l ih =>
    cases p with
    | mk n x =>
      simp only [join,computes]
      rw [ih]
      simp [words,List.foldl_append,List.count_append,Nat.add_assoc]

def test (l : List (Nat × Nat)) (t jobs : Nat) : Bool :=
  let q := join l 2 0
  decide (q.1-t = 1) && decide (q.2+t = jobs)

theorem split_shape {l : List (Nat × Nat)} {t jobs : Nat} (h : test l t jobs = true) :
    Complete 1 (words l t) ∧ (words l t).count 0 = jobs := by
  simp [test] at h
  have e := joined l 2 0 t
  rw [h.1,h.2] at e
  simp at e
  exact ⟨(exact 1 _).mp e.1.symm,e.2.symm⟩

#print axioms read_stack
#print axioms exact
#print axioms split_shape
end Exhaust.Shape
