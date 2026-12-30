import PairCost

/- Order-nine stable-pair cardinality from changes on a saturated chain.
   By OpenAI Codex, under the author’s direction. -/
namespace MarriageChain

def Enumerates {α : Type} (p : α → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → α, (∀ i, p (f i)) ∧ (∀ i j, f i = f j → i = j) ∧
    ∀ x, p x → ∃ i, f i = x

-- The finite pigeonhole proof is reused from ChainIdeals.lean.
theorem fin_size_bound {a b : Nat} (f : Fin a → Fin b)
    (hf : ∀ i j, f i = f j → i = j) : a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (f (Fin.last a))
    | succ b =>
      let top := (f (Fin.last a)).val
      let x (i : Fin a) := (f i.castSucc).val
      have diff (i : Fin a) : x i ≠ top := by
        intro h
        have t := hf i.castSucc (Fin.last a) (Fin.ext h)
        have q := congrArg Fin.val t
        change i.val = a at q
        omega
      have bound (i : Fin a) : x i < b+1 := (f i.castSucc).isLt
      let g : Fin a → Fin b := fun i =>
        ⟨if x i < top then x i else x i - 1, by
          have h := diff i
          have h' := bound i
          have h'' : top < b+1 := (f (Fin.last a)).isLt
          split <;> omega⟩
      have inj (i j : Fin a) (e : g i = g j) : i = j := by
        have h := congrArg Fin.val e
        change (if x i < top then x i else x i - 1) =
               (if x j < top then x j else x j - 1) at h
        have d := diff i
        have d' := diff j
        have eq : x i = x j := by split at h <;> split at h <;> omega
        have q := hf i.castSucc j.castSucc (Fin.ext eq)
        have v := congrArg Fin.val q
        exact Fin.ext v
      exact Nat.succ_le_succ (ih g inj)

theorem enum_le {α : Type} {p : α → Prop} {a b : Nat}
    (left : Enumerates p a) (right : Enumerates p b) : a ≤ b := by
  obtain ⟨f, hf, inj, _⟩ := left
  obtain ⟨g, _, _, full⟩ := right
  let h := fun i => Classical.choose (full (f i) (hf i))
  have eq (i) : g (h i) = f i := Classical.choose_spec (full (f i) (hf i))
  apply fin_size_bound h
  intro i j e
  apply inj
  rw [← eq i, ← eq j, e]

variable {n : Nat} {P : Profile n}

def HasPair (P : Profile n) (x : Fin n × Fin n) :=
  ∃ y, Stable P y ∧ y x.1 = x.2

def Participation (C : Chain P) (x : Fin n × Nat) :=
  x.2 < C.len ∧ Changed C x.2 x.1

theorem total_entries (C : Chain P) {t : Nat}
    (cost : Enumerates (Participation C) t) :
    Enumerates (fun x : Fin n × Nat => Entry C x.1 x.2) (n+t) := by
  obtain ⟨f, ok, inj, full⟩ := cost
  let g : Fin (n+t) → Fin n × Nat := fun i =>
    if h : i.val < n then (⟨i.val,h⟩, 0)
    else
      let x := f ⟨i.val-n, by omega⟩
      (x.1, x.2+1)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    unfold g
    split
    · exact ⟨Nat.zero_le _, Or.inl rfl⟩
    · rename_i h
      let j : Fin t := ⟨i.val-n, by omega⟩
      exact ⟨(ok j).1, Or.inr ⟨(f j).2, rfl, (ok j).2⟩⟩
  · intro i j e
    unfold g at e
    split at e <;> split at e
    · have k := congrArg Fin.val (congrArg Prod.fst e)
      exact Fin.ext k
    · have eq := congrArg Prod.snd e
      exact False.elim (Nat.succ_ne_zero _ eq.symm)
    · have eq := congrArg Prod.snd e
      exact False.elim (Nat.succ_ne_zero _ eq)
    · let a : Fin t := ⟨i.val-n, by omega⟩
      let b : Fin t := ⟨j.val-n, by omega⟩
      have m₁ := congrArg Prod.fst e
      have m₂ := congrArg Prod.snd e
      have z : f a = f b :=
        Prod.ext m₁ (Nat.succ.inj m₂)
      have k : i.val - n = j.val - n := congrArg Fin.val (inj _ _ z)
      apply Fin.ext
      omega
  · rintro ⟨m,k⟩ h
    change Entry C m k at h
    obtain ⟨bound, rfl | ⟨q,rfl,move⟩⟩ := h
    · refine ⟨⟨m.val,by omega⟩,?_⟩
      simp [g,m.isLt]
    · obtain ⟨i, eq⟩ := full (m,q) ⟨bound, move⟩
      refine ⟨⟨n+i.val,by omega⟩,?_⟩
      unfold g
      rw [dif_neg (show ¬n+i.val < n by omega)]
      have hidx : (⟨n+i.val-n,by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      simp [hidx,eq]

theorem size_pairs (C : Chain P) {t : Nat}
    (cost : Enumerates (Participation C) t) : Enumerates (HasPair P) (n+t) := by
  obtain ⟨g, ok, inj, full⟩ := total_entries C cost
  let f : Fin (n+t) → Fin n × Fin n := fun i => ((g i).1, C.atIndex (g i).2 (g i).1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    exact ⟨C.atIndex (g i).2, C.member _ (ok i).1, rfl⟩
  · intro i j e
    have d := congrArg Prod.fst e
    have a : (g i).1 = (g j).1 := d
    have b : C.atIndex (g i).2 (g i).1 = C.atIndex (g j).2 (g j).1 := congrArg Prod.snd e
    have h : Entry C (g j).1 (g i).2 := a ▸ ok i
    rw [a] at b
    apply inj
    apply Prod.ext a
    have p : HasPair P (f j) := ⟨_, C.member _ (ok j).1, rfl⟩
    obtain ⟨k,_,_,u⟩ := (pair_cost C (g j).1 (f j).2).mp p
    exact (u _ h b).trans (u _ (ok j) rfl).symm
  · rintro ⟨m,w⟩ h
    obtain ⟨k,hk,e,_⟩ := (pair_cost C m w).mp h
    obtain ⟨j,eq⟩ := full (m,k) hk
    exact ⟨j,by simp [f,eq,e]⟩

theorem cost79 {P : Profile 9} (C : Chain P) {t : Nat}
    (pairs : Enumerates (HasPair P) 79)
    (cost : Enumerates (Participation C) t) : t = 70 := by
  have a := enum_le pairs (size_pairs C cost)
  have b := enum_le (size_pairs C cost) pairs
  omega

#print axioms cost79
end MarriageChain
