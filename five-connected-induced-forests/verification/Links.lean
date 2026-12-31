import Check
namespace Plane267
set_option exponentiation.threshold 512
open Graph

theorem distinct_iff (l : List Nat) : distinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a t ih =>
    simp [distinct, List.nodup_cons, ih, Bool.eq_false_iff]

theorem upper_iff (u v : Nat) (l : List Nat) :
    (upper u l).testBit v = true ↔ v ∈ l ∧ u < v := by
  induction l with
  | nil => simp [upper]
  | cons a t ih =>
    rw [upper, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases h : u < a
    · simp [h, Nat.testBit_two_pow]
      grind
    · simp [h]
      grind

theorem pairs_fst (l : List Nat) : (pairs l).map Prod.fst = l := by
  cases l with
  | nil => rfl
  | cons a t => exact List.map_fst_zip (by simp)

theorem mem_fst {l : List Nat} {a b : Nat} (h : (a,b) ∈ pairs l) : a ∈ l := by
  have hm : a ∈ (pairs l).map Prod.fst := List.mem_map.mpr ⟨(a,b),h,rfl⟩
  rwa [pairs_fst] at hm

theorem mem_snd {l : List Nat} {a b : Nat} (h : (a,b) ∈ pairs l) : b ∈ l := by
  have hm : b ∈ (pairs l).map Prod.snd := List.mem_map.mpr ⟨(a,b),h,rfl⟩
  cases l with
  | nil => simp [pairs] at hm
  | cons x t =>
    rw [pairs, List.map_snd_zip (by simp)] at hm
    simp at hm ⊢
    exact hm.symm

theorem successor {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ b, (a,b) ∈ pairs l := by
  have hm : a ∈ (pairs l).map Prod.fst := by rwa [pairs_fst]
  obtain ⟨⟨v,w⟩,h1,h2⟩ := List.mem_map.mp hm
  change v = a at h2
  subst v
  exact ⟨w,h1⟩

theorem uniq_fst {s : List (Nat × Nat)} {a b c : Nat}
    (hs : (s.map Prod.fst).Nodup) (h : (a,b) ∈ s) (h' : (a,c) ∈ s) : b = c := by
  induction s with
  | nil => simp at h
  | cons p t ih =>
    rw [List.map_cons,List.nodup_cons] at hs
    rw [List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact congrArg Prod.snd (h.trans h'.symm)
    · subst p
      exact (hs.1 (List.mem_map.mpr ⟨_,h',rfl⟩)).elim
    · subst p
      exact (hs.1 (List.mem_map.mpr ⟨_,h,rfl⟩)).elim
    · exact ih hs.2 h h'

theorem row {u : Nat} (hu : u < 267) :
    5 ≤ (rot u).length ∧ (rot u).Nodup ∧
    (∀ v, v ∈ rot u → adj u v = true) ∧
    upper u (rot u) = (edgeBits >>> (267 * u)) % 2^267 ∧
    (u = 0 ∨ ∃ v, v ∈ rot u ∧ height v < height u) ∧
    ∀ p, p ∈ pairs (rot u) → (p.2,u) ∈ pairs (rot p.1) := by
  have h := List.all_eq_true.mp checked u (List.mem_range.mpr hu)
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,distinct_iff,List.all_eq_true,
    beq_iff_eq,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,and_assoc] at h
  exact h

theorem endpoints {u v : Nat} (h : adj u v = true) : u < 267 ∧ v < 267 ∧ u ≠ v := by
  simp [adj] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem upper_mem {u v : Nat} (h : adj u v = true) (huv : u < v) : v ∈ rot u := by
  obtain ⟨hu,hv,_⟩ := endpoints h
  apply ((upper_iff u v (rot u)).mp ?_).1
  rw [(row hu).2.2.2.1,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [adj, hu, hv, Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv)] at h
  simp [hv,h.2]

theorem turn_of_pair {u v w : Nat} (hu : u < 267) (h : (v,w) ∈ pairs (rot u)) :
    (w,u) ∈ pairs (rot v) :=
  (row hu).2.2.2.2.2 (v,w) h

theorem adjacency (u v : Nat) : v ∈ rot u ↔ adj u v = true := by
  constructor
  · intro h
    by_cases hu : u < 267
    · exact (row hu).2.2.1 v h
    · simp only [rot, if_neg hu, List.not_mem_nil] at h
  · intro h
    obtain ⟨_,hv,hn⟩ := endpoints h
    by_cases huv : u < v
    · exact upper_mem h huv
    · rw [adj_sym] at h
      obtain ⟨w,hw⟩ := successor (upper_mem h (by omega))
      exact mem_snd (turn_of_pair hv hw)

theorem turn {u v w : Nat} (h : (v,w) ∈ pairs (rot u)) :
    (w,u) ∈ pairs (rot v) :=
  turn_of_pair (endpoints ((adjacency u v).mp (mem_fst h))).1 h

theorem unique_turn {u v w z : Nat} (h : (v,w) ∈ pairs (rot u))
    (h' : (v,z) ∈ pairs (rot u)) : w = z := by
  have hu := (endpoints ((adjacency u v).mp (mem_fst h))).1
  exact uniq_fst (by rw [pairs_fst]; exact (row hu).2.1) h h'

inductive Reach : Nat → Prop where
  | root : Reach 0
  | step {u v : Nat} : Reach u → adj u v = true → Reach v

theorem connected (u : Nat) (hu : u < 267) : Reach u := by
  suffices ∀ n v, v < 267 → height v = n → Reach v from this _ u hu rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv he
    rcases (row hv).2.2.2.2.1 with rfl | ⟨w,hw,hwv⟩
    · exact Reach.root
    · have e := (adjacency v w).mp hw
      exact Reach.step (ih (height w) (by omega) w (endpoints e).2.1 rfl)
        (by rw [adj_sym]; exact e)
end Plane267
