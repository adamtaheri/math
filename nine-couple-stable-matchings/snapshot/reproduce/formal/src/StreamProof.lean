import Shape
import Stream
namespace StreamCheck
open Exhaust.Shape

def decode (b : ByteArray) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => word b i :: decode b n (i+4)

theorem feed_spec (b : ByteArray) (n i s z : Nat) :
    feed b n i s z = ((decode b n i).foldl step s, z + (decode b n i).count 0) := by
  induction n generalizing i s z with
  | zero => simp [feed,decode]
  | succ n ih =>
    rw [feed,decode]
    simp only [ih,List.foldl_cons,step]
    cases e : word b i <;> simp <;> omega

def stream : List ByteArray → Nat → Nat → Nat × Nat
  | [],s,z => (s,z)
  | b :: bs,s,z => let q := feed b (b.size / 4) 0 s z; stream bs q.1 q.2

def tape (blocks : List ByteArray) := blocks.flatMap (fun b => decode b (b.size/4) 0)

theorem stream_spec (blocks : List ByteArray) (s z : Nat) :
    stream blocks s z = ((tape blocks).foldl step s, z+(tape blocks).count 0) := by
  induction blocks generalizing s z with
  | nil => simp [stream,tape]
  | cons b bs ih =>
    simp [stream,feed_spec,ih,tape,List.foldl_append,List.count_append,Nat.add_assoc]

theorem checked (blocks : List ByteArray) (z : Nat) (h : stream blocks 2 0 = (1,z)) :
    Complete 1 (tape blocks) ∧ (tape blocks).count 0 = z := by
  rw [stream_spec] at h
  simp only [Prod.mk.injEq,Nat.zero_add] at h
  exact ⟨(Exhaust.Shape.exact 1 _).mp h.1,h.2⟩

#print axioms feed_spec
#print axioms checked
end StreamCheck
