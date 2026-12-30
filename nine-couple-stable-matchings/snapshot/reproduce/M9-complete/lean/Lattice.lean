/-
Stable lattice closure directly from strict rankings and the blocking definition.
Prepared under the author’s direction. Development by OpenAI Codex.
-/
import ChainIdeals
namespace MarriageChain
variable {n : Nat}

theorem onto_of_one {f : Matching n} (hf : ∀ i j, f i = f j → i = j) :
    ∀ a, ∃ i, f i = a := by
  induction n with
  | zero => intro a; exact Fin.elim0 a
  | succ n ih =>
    let z : Fin (n+1) := ⟨n,by omega⟩
    let sw : Fin (n+1) → Fin (n+1) := fun a =>
      if a = z then f z else if a = f z then z else a
    have inv (a) : sw (sw a) = a := by
      by_cases h : f z = z
      · by_cases k : a = z <;> simp [sw,h,k]
      · by_cases k : a = z
        · subst a; simp [sw,h]
        · by_cases l : a = f z
          · subst a; simp [sw,h]
          · simp [sw,k,l]
    have inj (a b) (h : sw a = sw b) : a = b := by
      exact (inv a).symm.trans ((congrArg sw h).trans (inv b))
    have top : sw (f z) = z := by
      by_cases h : f z = z <;> simp [sw,h]
    have lt (i : Fin n) : (sw (f i.castSucc)).val < n := by
      have e : sw (f i.castSucc) ≠ z := by
        intro h
        have t := hf _ _ (inj _ _ (h.trans top.symm))
        have t2 : i.val = n := congrArg (fun v : Fin (n+1) => v.val) t
        omega
      have e2 : (sw (f i.castSucc)).val ≠ n := fun h => e (Fin.ext h)
      have b := (sw (f i.castSucc)).isLt
      omega
    let g : Matching n := fun i => ⟨_,lt i⟩
    have hi (i j) (e : g i = g j) : i = j := by
      have v := congrArg Fin.val e
      have q : sw (f i.castSucc) = sw (f j.castSucc) := Fin.ext v
      have r := hf _ _ (inj _ _ q)
      exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) r)
    intro a
    by_cases hz : sw a = z
    · exact ⟨z,inj _ _ (top.trans hz.symm)⟩
    · have h : (sw a).val < n := by
        have e2 : (sw a).val ≠ n := fun h => hz (Fin.ext h)
        have b := (sw a).isLt
        omega
      obtain ⟨i,ei⟩ := ih hi ⟨_,h⟩
      exact ⟨i.castSucc,inj _ _ (Fin.ext (congrArg (fun x : Fin n => x.val) ei))⟩

variable {P : Profile n}

/-- A woman chose the worse husband in any selection no worse for each man. -/
theorem opposite {x z : Matching n} (hx : Stable P x) (lo : Below P z x)
    {i j} (e : z i = x j) : P.women (z i) j ≤ P.women (z i) i := by
  by_cases k : z i = x i
  · have r := hx.1.1 _ _ (e.symm.trans k)
    subst j
    exact Nat.le_refl _
  · have ne : rank P z i ≠ rank P x i := fun h => k (P.strictM _ _ _ h)
    have l : P.men i (x j) < P.men i (x i) := by
      rw [← e]
      exact Nat.lt_of_le_of_ne (lo i) ne
    rw [e]
    exact Nat.le_of_not_lt (fun h => hx.2 i j ⟨l,h⟩)

theorem lattice (P : Profile n) : LatticeLaws P := by
  have both (x y : Matching n) (hx : Stable P x) (hy : Stable P y) :
      ∃ z u, Stable P z ∧ Stable P u ∧
      (∀ i, rank P z i = min (rank P x i) (rank P y i)) ∧
      (∀ i, rank P u i = max (rank P x i) (rank P y i)) := by
    let z : Matching n := fun i => if rank P x i ≤ rank P y i then x i else y i
    let u : Matching n := fun i => if rank P x i ≤ rank P y i then y i else x i
    have choices (i) : (z i = x i ∧ u i = y i) ∨ (z i = y i ∧ u i = x i) := by
      by_cases h : rank P x i ≤ rank P y i <;> simp [z,u,h]
    have minval (i) : rank P z i = min (rank P x i) (rank P y i) := by
      change P.men i (if _ then x i else y i) = _
      split
      · exact (Nat.min_eq_left (by assumption)).symm
      · exact (Nat.min_eq_right (by unfold rank at *; omega)).symm
    have maxval (i) : rank P u i = max (rank P x i) (rank P y i) := by
      change P.men i (if _ then y i else x i) = _
      split
      · exact (Nat.max_eq_right (by assumption)).symm
      · exact (Nat.max_eq_left (by unfold rank at *; omega)).symm
    have zx : Below P z x := fun i => by rw [minval i]; omega
    have zy : Below P z y := fun i => by rw [minval i]; omega
    have bad {i j} (e : z i = z j) : P.women (z i) j ≤ P.women (z i) i := by
      rcases choices j with h | h
      · exact opposite hx zx (e.trans h.1)
      · exact opposite hy zy (e.trans h.1)
    have injz (i j) (e : z i = z j) : i = j := by
      have b := bad e.symm
      rw [← e] at b
      exact P.strictW _ _ _ (Nat.le_antisymm b (bad e))
    have sz : Stable P z := by
      refine ⟨⟨injz,onto_of_one injz⟩,?_⟩
      intro i j
      rintro ⟨a,b⟩
      rcases choices j with h | h
      · rw [h.1] at a b
        exact hx.2 i j ⟨Nat.lt_of_lt_of_le a (zx i),b⟩
      · rw [h.1] at a b
        exact hy.2 i j ⟨Nat.lt_of_lt_of_le a (zy i),b⟩
    have wiring {i k} (e : u i = z k) :
        (u i = x i ∧ u i = y k) ∨ (u i = y i ∧ u i = x k) := by
      rcases choices i with a|a <;> rcases choices k with b|b
      · exact Or.inr ⟨a.2,e.trans b.1⟩
      · have h := hy.1.1 i k (a.2.symm.trans (e.trans b.1))
        subst i
        exact Or.inr ⟨a.2,e.trans a.1⟩
      · have h := hx.1.1 i k (a.2.symm.trans (e.trans b.1))
        subst i
        exact Or.inl ⟨a.2,e.trans a.1⟩
      · exact Or.inl ⟨a.2,e.trans b.1⟩
    have inju (i j) (e : u i = u j) : i = j := by
      obtain ⟨k,ek⟩ := sz.1.2 (u i)
      rcases wiring ek.symm with a|a <;> rcases wiring (e.symm.trans ek.symm) with b|b
      · exact hx.1.1 _ _ (a.1.symm.trans (e.trans b.1))
      · exact (hx.1.1 i k (a.1.symm.trans (e.trans b.2))).trans
          (hy.1.1 k j (a.2.symm.trans (e.trans b.1)))
      · exact (hy.1.1 i k (a.1.symm.trans (e.trans b.2))).trans
          (hx.1.1 k j (a.2.symm.trans (e.trans b.1)))
      · exact hy.1.1 _ _ (a.1.symm.trans (e.trans b.1))
    have happy (j) : ∃ a b, u j = x a ∧ u j = y b ∧
          P.women (u j) j ≤ P.women (u j) a ∧ P.women (u j) j ≤ P.women (u j) b := by
      obtain ⟨k,ek⟩ := sz.1.2 (u j)
      rcases wiring ek.symm with h|h
      · have t := opposite hx zx (ek.trans h.1)
        rw [ek] at t
        exact ⟨j,k,h.1,h.2,Nat.le_refl _,t⟩
      · have t := opposite hy zy (ek.trans h.1)
        rw [ek] at t
        exact ⟨k,j,h.2,h.1,t,Nat.le_refl _⟩
    have su : Stable P u := by
      refine ⟨⟨inju,onto_of_one inju⟩,?_⟩
      intro i j
      rintro ⟨a,b⟩
      obtain ⟨s,t,hs,ht,ls,lt⟩ := happy j
      rcases choices i with h|h
      · have d := Nat.lt_of_lt_of_le b lt
        rw [h.2,ht] at a
        rw [ht] at d
        exact hy.2 i t ⟨a,d⟩
      · have d := Nat.lt_of_lt_of_le b ls
        rw [h.2,hs] at a
        rw [hs] at d
        exact hx.2 i s ⟨a,d⟩
    exact ⟨z,u,sz,su,minval,maxval⟩
  constructor
  · intro x y hx hy
    obtain ⟨z,u,sz,_,h,_⟩ := both x y hx hy
    exact ⟨z,sz,h⟩
  · intro x y hx hy
    obtain ⟨z,u,_,su,_,h⟩ := both x y hx hy
    exact ⟨u,su,h⟩

#print axioms MarriageChain.lattice
end MarriageChain
