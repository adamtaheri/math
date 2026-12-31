import Upper
import Edges
namespace Cert

def code : List Nat → Nat
  | [] => 0
  | x::t => 2^x ||| code t
theorem bit_mem (L : List Nat) (i : Nat) : (code L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [code]
  | cons x t ih => rw [code,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=x)]

theorem short {L : List Nat} (h : L.Nodup) (R : List Nat)
    (sub : ∀ x ∈ L, x ∈ R) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x t ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have a := sub x (by simp)
    have b := ih nd (R.erase x) (by
      intro z hz
      rw [List.mem_erase_of_ne (by intro e; subst z; exact notin hz)]
      exact sub z (by simp [hz]))
    rw [List.length_erase_of_mem a] at b
    have : 0 < R.length := List.length_pos_of_mem a
    simp only [List.length_cons]
    omega

theorem pop (S n : Nat) :
    ((List.range n).filter S.testBit).length = Disk.weight S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,Disk.weight]
    cases h : S.testBit n <;> simp [h]

def edge (i j : Nat) : Prop := (i,j) ∈ Graph.edges267 ∨ (j,i) ∈ Graph.edges267
def walk : Nat → List Nat → Prop
  | _, [] => True
  | x, y::t => edge x y ∧ walk y t

def HasCycle (L : List Nat) : Prop :=
  ∃ a b c : Nat, ∃ t : List Nat, (a::b::c::t).Nodup ∧
    (∀ x ∈ (a::b::c::t), x ∈ L) ∧ walk a (b::c::(t ++ [a]))

theorem trunc {x : Nat} {l : List Nat} (r : List Nat)
    (h : walk x (l ++ r)) : walk x l := by
  induction l generalizing x with
  | nil => trivial
  | cons u t ih =>
    rw [List.cons_append,walk] at h
    exact ⟨h.1,ih h.2⟩

theorem close {x z : Nat} {l : List Nat} (h : walk x (l ++ [z])) {a : Nat}
    (e : edge z a) : walk x (l ++ [z,a]) := by
  induction l generalizing x with
  | nil => exact ⟨h.1,e,trivial⟩
  | cons y r ih =>
    rw [List.cons_append,walk] at h
    exact ⟨h.1,ih h.2⟩


theorem extend {L : List Nat} {A : SetN}
    (sub : ∀ x, A x → x ∈ L) (st : ∀ x, A x → Two A x)
    (n : Nat) (a b : Nat) (t : List Nat) (nd : (a::b::t).Nodup)
    (inside : ∀ x ∈ (a::b::t), A x) (w : walk a (b::t))
    (len : L.length < n + (a::b::t).length) : HasCycle L := by
  induction n generalizing a b t with
  | zero =>
    have := short nd L (fun x h => sub x (inside x h))
    omega
  | succ n ih =>
    obtain ⟨u,v,hu,hv,d,au,av⟩ := st a (inside a (by simp))
    obtain ⟨z,hz,zb,az⟩ : ∃ z, A z ∧ z ≠ b ∧ Graph.adj a z = true := by
      by_cases e : u = b
      · exact ⟨v,hv,by omega,av⟩
      · exact ⟨u,hu,e,au⟩
    have za : z ≠ a := by intro e; rw [e,Graph.adj_irrefl] at az; contradiction
    have e : edge z a := (Graph.adj_iff_edges z a).mp (by rw [Graph.adj_sym]; exact az)
    by_cases hit : z ∈ t
    · obtain ⟨q,r,rfl⟩ := List.mem_iff_append.mp hit
      have p : (a::b::(q ++ [z])).Sublist (a::b::(q ++ z::r)) := by
        simp
      have path : walk b (q ++ [z]) := trunc r (by simpa using w.2)
      have cycle : walk a (b::((q ++ [z]) ++ [a])) :=
        ⟨w.1,by simpa using close path e⟩
      generalize eq : q ++ [z] = U at p cycle
      cases U with
      | nil => simp at eq
      | cons c tail =>
        exact ⟨a,b,c,tail,p.nodup nd,
          fun x hx => sub x (inside x (p.subset hx)),cycle⟩
    · have extnd := List.nodup_cons.mpr (show z ∉ (a::b::t) ∧ (a::b::t).Nodup from
        ⟨by simp [za,zb,hit],nd⟩)
      apply ih z a (b::t) extnd _ ⟨e,w⟩
      · simp only [List.length_cons] at *
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|ht
        · exact hz
        · exact inside x ht


theorem cycle_of_large (L : List Nat) (nd : L.Nodup)
    (rangeL : ∀ x ∈ L, x < 267) (large : 134 ≤ L.length) : HasCycle L := by
  have size : 134 ≤ Disk.weight (code L) 267 := by
    rw [← pop]
    apply Nat.le_trans large
    apply short nd
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (rangeL x hx),(bit_mem L x).mpr hx⟩
  apply Classical.byContradiction
  intro no
  apply no_134 (code L) size
  intro A aL ne st
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,c,hb,_,_,ab,_⟩ := st a ha
  have d : a ≠ b := by intro e; rw [e,Graph.adj_irrefl] at ab; contradiction
  apply no
  apply extend (fun x hx => (bit_mem L x).mp (aL x hx).2) st L.length a b []
    (by simp [d]) _ ⟨(Graph.adj_iff_edges a b).mp ab,trivial⟩
  · simp
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb

#print axioms cycle_of_large
end Cert
