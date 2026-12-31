import Cycle
import Lower
namespace Cert
theorem middle {a b c r : Nat} {t : List Nat} (A : SetN)
    (all : ∀ x ∈ a::b::c::t, A x)
    (nd : (a::b::c::t).Nodup) (last : A r) (fresh : r ∉ b::c::t)
    (w : walk a (b::c::(t ++ [r]))) :
    (∀ x ∈ b::c::t, Two A x) ∧ (∃ z ∈ c::t, Graph.adj r z = true) := by
  induction t generalizing a b c with
  | nil =>
    have ab := (Graph.adj_iff_edges a b).mpr w.1
    have bc := (Graph.adj_iff_edges b c).mpr w.2.1
    have cr := (Graph.adj_iff_edges c r).mpr w.2.2.1
    have ac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have br : b ≠ r := fun e => fresh (by simp [e])
    refine ⟨?_,c,by simp,by rw [Graph.adj_sym]; exact cr⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨a,c,all a (by simp),all c (by simp),ac,by rw [Graph.adj_sym]; exact ab,bc⟩
    · exact ⟨b,r,all b (by simp),last,br,by rw [Graph.adj_sym]; exact bc,cr⟩
  | cons d t ih =>
    have recu := ih (a:=b) (b:=c) (c:=d)
      (fun x h => all x (List.mem_cons_of_mem a h)) (List.nodup_cons.mp nd).2
      (fun h => fresh (List.mem_cons_of_mem b h)) w.2
    obtain ⟨u,⟨z,hz,e⟩⟩ := recu
    refine ⟨?_,z,List.mem_cons_of_mem _ hz,e⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · have ac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      exact ⟨a,c,all a (by simp),all c (by simp),ac,
        by rw [Graph.adj_sym]; exact (Graph.adj_iff_edges _ _).mpr w.1,
        (Graph.adj_iff_edges _ _).mpr w.2.1⟩
    · exact u x h


theorem acyclic {S : Nat} {L : List Nat} (f : Forest S)
    (sub : ∀ x ∈ L, Sel S x) : ¬ HasCycle L := by
  rintro ⟨a,b,c,t,nd,mem,w⟩
  let A : SetN := fun x => x ∈ (a::b::c::t)
  obtain ⟨rest,z,hz,az⟩ := middle (r:=a) A (fun x h => h) nd List.mem_cons_self
      (List.nodup_cons.mp nd).1 w
  apply f A (fun x h => sub x (mem x h)) ⟨a,List.mem_cons_self⟩
  intro x hx
  rcases List.mem_cons.mp hx with e|m
  · subst x
    have bz : b ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (eq.symm ▸ hz)
    exact ⟨b,z,by simp [A],List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz),bz,
      (Graph.adj_iff_edges _ _).mpr w.1,az⟩
  · exact rest x m

theorem matching : ∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, x < 267) ∧ L.length = 133 ∧ ¬ HasCycle L := by
  obtain ⟨S,_,f,w⟩ := lower
  refine ⟨(List.range 267).filter S.testBit, List.nodup_range.filter _,
    fun x h => List.mem_range.mp (List.mem_filter.mp h).1,(pop S 267).trans w, acyclic f ?_⟩
  exact fun _ h => ⟨List.mem_range.mp (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
#print axioms matching
end Cert
