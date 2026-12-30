import Std

/- Independent positive-flow generation on the support graph of a layer. -/
namespace Alloc
abbrev Slot := Fin 8
abbrev Edge := Slot × Slot
abbrev Entry := Edge × Nat
abbrev Margin := Slot → Nat

def dec (u : Margin) (i : Slot) (k : Nat) : Margin :=
  fun a => if a = i then u a - k else u a

def empty (u : Margin) := (List.finRange 8).all (fun i => u i == 0)

def enum : List Edge → Margin → Margin → List (List Entry)
  | [], u,v => if empty u && empty v then [[]] else []
  | e::l,u,v =>
     (List.range (min (u e.1) (v e.2))).flatMap fun k =>
       (enum l (dec u e.1 (k+1)) (dec v e.2 (k+1))).map ((e,k+1) :: ·)

def sum (side : Edge → Slot) (l : List Entry) (a : Slot) :=
  (l.map fun p => if side p.1 = a then p.2 else 0).sum

def Fits (es : List Edge) (u v : Margin) (l : List Entry) : Prop :=
  l.map Prod.fst = es ∧ (∀ p ∈ l, 0 < p.2) ∧
    (∀ i, sum Prod.fst l i = u i) ∧ (∀ i, sum Prod.snd l i = v i)

theorem child {e : Edge} {k : Nat} {l : List Entry} {u : Margin}
    {side : Edge → Slot} :
    (∀ a, sum side ((e,k)::l) a = u a) ↔
    k ≤ u (side e) ∧ (∀ a, sum side l a = dec u (side e) k a) := by
  have eq (a : Slot) : sum side ((e,k)::l) a =
      (if side e = a then k else 0) + sum side l a := by simp [sum]
  constructor
  · intro h
    have z := h (side e)
    rw [eq,if_pos rfl] at z
    refine ⟨by omega, fun a => ?_⟩
    by_cases ha : a = side e
    · subst a; rw [dec,if_pos rfl]; omega
    · simpa [eq,dec,ha,Ne.symm ha] using h a
  · rintro ⟨b,h⟩ a
    rw [eq,h,dec]
    by_cases ha : a = side e
    · subst a; simp; omega
    · simp [ha,Ne.symm ha]

theorem empty_spec (u : Margin) : empty u = true ↔ ∀ i, u i = 0 := by
  simp [empty,List.all_eq_true]

theorem complete (es : List Edge) (u v : Margin) (l : List Entry) :
    l ∈ enum es u v ↔ Fits es u v l := by
  induction es generalizing u v l with
  | nil =>
    cases l with
    | nil =>
      simp [enum, Fits, sum, empty_spec]
      simp only [eq_comm (a:=0)]
    | cons e l =>
      simp [enum,Fits]
  | cons e es ih =>
    cases l with
    | nil => simp [enum,Fits]
    | cons x l =>
      obtain ⟨f,k⟩ := x
      constructor
      · intro mem
        rw [enum,List.mem_flatMap] at mem
        obtain ⟨a,ha,mem⟩ := mem
        rw [List.mem_map] at mem
        obtain ⟨r,hr,eq⟩ := mem
        simp only [List.cons.injEq,Prod.mk.injEq] at eq
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
        obtain ⟨key,pos,s,d⟩ := (ih _ _ _).mp hr
        have h := List.mem_range.mp ha
        exact ⟨by simp [key], List.forall_mem_cons.mpr ⟨Nat.succ_pos _,pos⟩,
          child.mpr ⟨by omega,s⟩,child.mpr ⟨by omega,d⟩⟩
      · rintro ⟨key,pos,s,d⟩
        simp only [List.map_cons,List.cons.injEq] at key
        obtain ⟨rfl,key⟩ := key
        obtain ⟨h,tailpos⟩ := List.forall_mem_cons.mp pos
        change 0 < k at h
        obtain ⟨a,s⟩ := child.mp s
        obtain ⟨b,d⟩ := child.mp d
        cases k with
        | zero => contradiction
        | succ k =>
          rw [enum,List.mem_flatMap]
          exact ⟨k,List.mem_range.mpr (by omega), List.mem_map.mpr
            ⟨l,(ih _ _ _).mpr ⟨key,tailpos,s,d⟩,rfl⟩⟩

def agree (es : List Edge) (u v : Margin) (declared : List (List Entry)) : Bool :=
  (enum es u v).all (fun a => declared.contains a) &&
  declared.all (fun a => (enum es u v).contains a)

theorem checked {es : List Edge} {u v : Margin} {declared : List (List Entry)}
    (ok : agree es u v declared = true) (l : List Entry) :
    l ∈ declared ↔ Fits es u v l := by
  simp only [agree,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  rw [← complete]
  exact ⟨ok.2 l,ok.1 l⟩
#print axioms complete
#print axioms checked
end Alloc
