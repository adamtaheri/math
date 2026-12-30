import CoverCycle
import Frontier
namespace MarriageChain

/-- A bounded injection provides a finite enumeration. -/
theorem finite_code {α : Type} (f : α → Nat) (d : Nat) (p : α → Prop)
    (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (bound : ∀ x, p x → f x < d) : ∃ k, Enumerates p k := by
  induction d generalizing p with
  | zero =>
    refine ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro x hx
    have t := bound x hx
    omega
  | succ d ih =>
    by_cases top : ∃ x, p x ∧ f x = d
    · obtain ⟨x,hx,eq⟩ := top
      let q := fun y => p y ∧ f y < d
      obtain ⟨k,g,hg,one,all⟩ := ih q (fun a b ha hb => inj a b ha.1 hb.1) (fun _ h => h.2)
      let h := fun i : Fin (k+1) => if v : i.val < k then g ⟨i.val,v⟩ else x
      refine ⟨k+1,h,?_,?_,?_⟩
      · intro i
        unfold h
        split
        · exact (hg _).1
        · exact hx
      · intro i j e
        unfold h at e
        split at e <;> split at e
        · have z := congrArg Fin.val (one _ _ e)
          exact Fin.ext z
        · rename_i hi _
          have u := (hg ⟨i.val,hi⟩).2
          rw [e,eq] at u
          omega
        · rename_i _ hj
          have u := (hg ⟨j.val,hj⟩).2
          rw [←e,eq] at u
          omega
        · exact Fin.ext (by omega)
      · intro y hy
        by_cases v : f y = d
        · have xy := inj _ _ hx hy (eq.trans v.symm)
          exact ⟨Fin.last k,by simp [h,xy]⟩
        · have b := bound y hy
          obtain ⟨i,e⟩ := all y ⟨hy,by omega⟩
          exact ⟨i.castSucc,by simp [h,i.isLt,e]⟩
    · apply ih p inj
      intro x hx
      have v : f x ≠ d := fun e => top ⟨x,hx,e⟩
      have a := bound x hx
      omega

theorem finite_participation {n : Nat} {P : Profile n} (C : Chain P) :
    ∃ k, Enumerates (Participation C) k := by
  let f := fun x : Fin n × Nat => C.len * x.1.val + x.2
  have sep (x : Fin n × Nat) (h : Participation C x) :
      f x < C.len * (x.1.val+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left h.1 _
  apply finite_code f (C.len * n)
  · have lt (x y : Fin n × Nat) (hx : Participation C x) (less : x.1.val < y.1.val) :
        f x < f y :=
      Nat.lt_of_lt_of_le (sep x hx)
        (Nat.le_trans (Nat.mul_le_mul_left C.len less) (Nat.le_add_right _ _))
    intro x y hx hy e
    have a : ¬ x.1.val < y.1.val := fun h => Nat.ne_of_lt (lt x y hx h) e
    have b : ¬ y.1.val < x.1.val := fun h => Nat.ne_of_lt (lt y x hy h) e.symm
    have same : x.1 = y.1 := Fin.ext (by omega)
    unfold f at e
    rw [same] at e
    exact Prod.ext same (Nat.add_left_cancel e)
  · intro x h
    exact Nat.lt_of_lt_of_le (sep x h) (Nat.mul_le_mul_left _ x.1.isLt)

def levels {n : Nat} {P : Profile n} (C : Chain P) : Events C (Fin C.len) where
  time i := i.val
  participates i := Changed C i.val
  time_ok i := i.isLt
  sound _ _ h := h
  complete k hk _ h := ⟨⟨k,hk⟩,rfl,h⟩

theorem represents {P : Profile 9} (pairs : Enumerates (HasPair P) 79) :
    ∃ C : Chain P, Enumerates (Participation C) 70 ∧
     (∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1))) ∧
     (∀ i k j, Entry C i k → j < k → C.atIndex j i ≠ C.atIndex k i) := by
  have nonempty : ∃ x, Stable P x := by
    obtain ⟨f,good,_⟩ := pairs
    obtain ⟨x,sx,_⟩ := good 0
    exact ⟨x,sx⟩
  obtain ⟨C,cycles⟩ := chain_cycles P nonempty
  obtain ⟨k,enum⟩ := finite_participation C
  have value := cost79 C pairs enum
  rw [value] at enum
  exact ⟨C,enum,cycles,fun i _ _ => entry_new C i⟩

open MarriageUpper
/-- The computational premise must hold on every genuine 70-participation
    chain. Events are exactly the chain steps, with the changed men as
    their participants. Physical prefixes are allowed as vertices. -/
theorem upper79 {P : Profile 9} (pairs : Enumerates (HasPair P) 79)
    {X I : Type} (S : System X I) (D : System.Table X I)
    (valid : S.Valid) (checked : S.Checked D 421 70)
    (computation : ∀ C : Chain P, Enumerates (Participation C) 70 →
      (∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1))) →
      (∀ i k j, Entry C i k → j < k → C.atIndex j i ≠ C.atIndex k i) →
      ∃ x z, D.cost z = 70 ∧ Path S.edge x z ∧ S.covered D x ∧
        (∃ code : {A : Fin C.len → Prop // Ideal (levels C) A} → Fin (S.score z),
          ∀ u v, code u = code v → u = v) ∧
        (∀ w, ¬ S.Admits D 421 70 x z w))
    {a : Nat} (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j) : a ≤ 420 := by
  obtain ⟨C,enum,cycles,norepeat⟩ := represents pairs
  obtain ⟨x,z,cz,path,root,⟨code,unique⟩,excluded⟩ := computation C enum cycles norepeat
  have cost : Enumerates (Participation C) (D.cost z) := by rw [cz]; exact enum
  exact S.case79 D (levels C) pairs valid checked cost path root code unique excluded family good distinct
#print axioms represents
#print axioms upper79
end MarriageChain
