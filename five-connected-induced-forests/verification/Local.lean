import Disk
import Support
namespace Cert
set_option maxHeartbeats 7000000

def part (S o : Nat) := (S >>> o) % (2^22)
def count (S o : Nat) := Disk.weight (part S o) 22
theorem small (S o : Nat) : part S o < 2^22 := Nat.mod_lt _ (by decide)
theorem part_bit {i : Nat} (S o : Nat) (h : i < 22) :
    (part S o).testBit i = S.testBit (o+i) := by
  rw [part,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]; simp [h]

def Fits (o : Nat) : Bool :=
  (List.range 22).all fun i => (List.range 22).all fun j =>
     !Disk.adj i j || Graph.adj (o+i) (o+j)
theorem fits {o i j : Nat} (h : Fits o = true) (a : i < 22) (b : j < 22)
    (e : Disk.adj i j = true) : Graph.adj (o+i) (o+j) = true := by
  have m := List.all_eq_true.mp h i (List.mem_range.mpr a)
  have n := List.all_eq_true.mp m j (List.mem_range.mpr b)
  simpa [e] using n

def Ports (o : Nat) (P : SetN) : Prop :=
  ∀ i, i < 22 → Disk.adj i 22 = true → ∃ y, y < o ∧ P y ∧ Graph.adj (o+i) y = true

def Positions (o : Nat) (C : List Nat) : SetN :=
  fun y => ∃ i, i ∈ C ∧ i < 22 ∧ y = o+i

theorem supported {o : Nat} {P : SetN} {C : List Nat}
    (f : Fits o = true) (b : ∀ i ∈ C, i < 23)
    (p : 22 ∈ C → Ports o P)
    (t : Disk.core C = true) :
    (∃ y, Positions o C y) ∧ Stuck (Positions o C) P := by
  rw [Disk.core, Bool.and_eq_true, List.all_eq_true] at t
  have nbr : ∀ i ∈ C, ∃ j ∈ C, Disk.adj i j = true ∧
      ∃ k ∈ C, j ≠ k ∧ Disk.adj i k = true := by
    intro i hi
    simpa [Disk.two,List.any_eq_true] using t.2 i hi
  constructor
  · obtain ⟨i,hi⟩ : ∃ i, i ∈ C := by
      cases C with
      | nil => simp at t
      | cons j l => exact ⟨j,by simp⟩
    obtain ⟨j,hj,_,k,hk,d,_⟩ := nbr i hi
    by_cases h : j < 22
    · exact ⟨o+j,j,hj,h,rfl⟩
    · exact ⟨o+k,k,hk,by have := b j hj; have := b k hk; omega,rfl⟩
  · rintro x ⟨i,hi,li,rfl⟩
    obtain ⟨j,hj,a,k,hk,d,c⟩ := nbr i hi
    have lift : ∀ v ∈ C, Disk.adj i v = true →
        ∃ w, Join (Positions o C) P w ∧ Graph.adj (o+i) w = true ∧
          ((v < 22 ∧ w = o+v) ∨ (v = 22 ∧ w < o)) := by
      intro v hv e
      by_cases l : v < 22
      · exact ⟨o+v,Or.inl ⟨v,hv,l,rfl⟩,fits f li l e,Or.inl ⟨l,rfl⟩⟩
      · have eq : v = 22 := by have := b v hv; omega
        subst v
        obtain ⟨w,sm,hp,ed⟩ := p hv i li e
        exact ⟨w, Or.inr hp,ed, Or.inr ⟨rfl,sm⟩⟩
    obtain ⟨w,hw,iw,mw⟩ := lift j hj a
    obtain ⟨z,hz,iz,mz⟩ := lift k hk c
    exact ⟨w,z,hw,hz,by omega,iw,iz⟩


theorem disk_bound {S o : Nat} (f : Forest S) (ok : o+22 ≤ 267)
    (fit : Fits o = true) : count S o ≤ 11 := by
  have ap : (part S o).testBit 22 = false := Nat.testBit_lt_two_pow (small S o)
  have hf : Disk.Forest (part S o) := by
    intro C h
    cases t : Disk.core C with
    | false => rfl
    | true =>
      have hn : 22 ∈ C → Ports o (fun _ => False) := by
        intro mem
        have := (h 22 mem).2
        rw [ap] at this
        contradiction
      obtain ⟨non,st⟩ := supported fit (fun i hi => (h i hi).1) hn t
      exfalso
      apply f (Positions o C) _ non
      · exact fun x hx => mono (st x hx) (fun _ a => a.elim id False.elim)
      · rintro x ⟨i,hi,li,rfl⟩
        exact ⟨by omega,by rw [← part_bit S o li]; exact (h i hi).2⟩
  apply Nat.le_of_not_gt
  intro big
  have w : 12 ≤ Disk.weight (part S o) 23 := by
    rw [Disk.weight, ap]
    exact big
  have := (Disk.local_bound _ (by have := small S o; omega) hf w).1
  rw [ap] at this
  contradiction


theorem force {S o : Nat} {X P : SetN} (s : Safe X P)
    (sub : ∀ i, i < 22 → S.testBit (o+i) = true → X (o+i))
    (fit : Fits o = true) (ports : Ports o P)
    (full : 11 ≤ count S o) : X (o+1) ∨ X (o+6) := by
  let T := 2^22 + part S o
  have ht : T < 2^23 := by unfold T; have := small S o; omega
  have hb : ∀ i, i < 22 → T.testBit i = S.testBit (o+i) := by
    intro i hi
    unfold T
    rw [Nat.testBit_two_pow_add_gt hi,part_bit S o hi]
  have hf : Disk.Forest T := by
    intro C h
    cases t : Disk.core C with
    | false => rfl
    | true =>
      obtain ⟨non,st⟩ := supported fit (fun i hi => (h i hi).1) (fun _ => ports) t
      exfalso
      apply s (Positions o C) _ non st
      rintro x ⟨i,hi,li,rfl⟩
      exact sub i li (by rw [← hb i li]; exact (h i hi).2)
  have same : ∀ n, n ≤ 22 → Disk.weight T n = Disk.weight (part S o) n := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [Disk.weight,Disk.weight,ih (by omega),hb n hn,part_bit S o hn]
  have w : 12 ≤ Disk.weight T 23 := by
    rw [Disk.weight, same 22 (by decide)]
    have ap : T.testBit 22 = true := by
      unfold T
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (small S o)]
      rfl
    rw [ap]
    exact Nat.succ_le_succ full
  rcases (Disk.local_bound T ht hf w).2 with a|a
  · exact Or.inl (sub 1 (by decide) ((hb 1 (by decide)) ▸ a))
  · exact Or.inr (sub 6 (by decide) ((hb 6 (by decide)) ▸ a))
end Cert
