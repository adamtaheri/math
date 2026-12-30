import Lattice
/- Existence of a saturated chain without numerical or enumeration hypotheses.
   OpenAI Codex, under the author’s direction. -/
namespace MarriageChain

theorem leastNat {α : Type} (p : α → Prop) (r : α → Nat) (nonempty : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → r x ≤ r y := by
  suffices aux : ∀ k, (∃ x, p x ∧ r x ≤ k) → ∃ x, p x ∧ ∀ y, p y → r x ≤ r y by
    obtain ⟨x,h⟩ := nonempty
    exact aux (r x) ⟨x,h,Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨x,hx,h⟩
    exact ⟨x,hx,fun y _ => by omega⟩
  | succ k ih =>
    intro h
    by_cases l : ∃ x, p x ∧ r x ≤ k
    · exact ih l
    obtain ⟨x,hx,e⟩ := h
    refine ⟨x,hx,?_⟩
    intro y hy
    have gt : ¬ r y ≤ k := fun v => l ⟨y,hy,v⟩
    omega

def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f (Fin.last n) + total (fun i => f i.castSucc)

variable {n : Nat} {P : Profile n}

theorem total_mono {f g : Fin n → Nat} (le : ∀ i, f i ≤ g i) :
    total f ≤ total g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (le _) (ih fun i => le i.castSucc)

theorem total_eq {f g : Fin n → Nat} (le : ∀ i, f i ≤ g i)
    (back : total g ≤ total f) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    let a : Fin n → Nat := fun i => f i.castSucc
    let b : Fin n → Nat := fun i => g i.castSucc
    have top := le (Fin.last n)
    have lo : ∀ i, a i ≤ b i := fun i => le i.castSucc
    have bottom := total_mono lo
    change g (Fin.last n) + total b ≤ f (Fin.last n) + total a at back
    have eq := ih lo (by omega)
    funext i
    by_cases h : i.val = n
    · have e : i = Fin.last n := Fin.ext h
      rw [e]
      omega
    · let j : Fin n := ⟨i.val, by omega⟩
      have e : i = j.castSucc := Fin.ext rfl
      rw [e]
      exact congrFun eq j

theorem total_member (f : Fin n → Nat) (i : Fin n) : f i ≤ total f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [total]
    by_cases h : i.val = n
    · have e : i = Fin.last n := Fin.ext h
      rw [e]
      exact Nat.le_add_right _ _
    · let j : Fin n := ⟨i.val, by omega⟩
      have e : i = j.castSucc := Fin.ext rfl
      have low := ih (fun k => f k.castSucc) j
      rw [e]
      exact Nat.le_trans low (Nat.le_add_left _ _)

def potential (P : Profile n) (x : Matching n) := total (rank P x)

theorem ordered_equal {x y : Matching n} (b : Below P x y)
    (e : potential P y ≤ potential P x) : x = y := by
  have eq := total_eq (f:=rank P x) (g:=rank P y) b e
  exact funext fun i => P.strictM i _ _ (congrFun eq i)

theorem extremes (P : Profile n) (nonempty : ∃ x, Stable P x) :
    ∃ lo hi, Stable P lo ∧ Stable P hi ∧
      (∀ y, Stable P y → Below P lo y) ∧ (∀ y, Stable P y → Below P y hi) := by
  let B := total (fun i => total (P.men i))
  have bounded (x : Matching n) : potential P x ≤ B :=
    total_mono fun i => total_member (P.men i) (x i)
  obtain ⟨lo,left,minimum⟩ := leastNat (Stable P) (potential P) nonempty
  obtain ⟨hi,right,maximum⟩ := leastNat (Stable P) (fun x => B - potential P x) nonempty
  refine ⟨lo,hi,left,right,?_,?_⟩
  · intro y sy
    obtain ⟨x,sx,h⟩ := (lattice P).meet lo y left sy
    have b : Below P x lo := fun i => by rw [h i]; omega
    have e := ordered_equal b (minimum x sx)
    rw [← e]
    intro i
    rw [h i]
    omega
  · intro y sy
    obtain ⟨x,sx,h⟩ := (lattice P).join hi y right sy
    have b : Below P hi x := fun i => by rw [h i]; omega
    have g : B - potential P hi ≤ B - potential P x := maximum x sx
    have c := bounded x
    have e := ordered_equal b (by omega)
    rw [e]
    intro i
    rw [h i]
    omega

structure Segment (P : Profile n) (x z : Matching n) where
  len : Nat
  atIndex : Nat → Matching n
  left : atIndex 0 = x
  right : atIndex len = z
  member : ∀ k, k ≤ len → Stable P (atIndex k)
  ordered : ∀ a b, a ≤ b → b ≤ len → Below P (atIndex a) (atIndex b)
  strict : ∀ k, k < len → atIndex k ≠ atIndex (k+1)
  cover : ∀ k, k < len → ∀ y, Stable P y → Below P (atIndex k) y →
    Below P y (atIndex (k+1)) → y = atIndex k ∨ y = atIndex (k+1)

theorem segment (P : Profile n) (z : Matching n) (sz : Stable P z)
    (top : ∀ y, Stable P y → Below P y z)
    (k : Nat) (x : Matching n) (sx : Stable P x)
    (bound : potential P z ≤ potential P x + k) : Nonempty (Segment P x z) := by
  by_cases eq : x = z
  · subst x
    exact ⟨⟨0, fun _ => z, rfl, rfl, fun _ _ => sz,
      fun _ _ _ _ _ => Nat.le_refl _, fun _ h => by omega, fun _ h => by omega⟩⟩
  let A := fun u => Stable P u ∧ Below P x u ∧ x ≠ u
  obtain ⟨u,⟨su,b,ne⟩,small⟩ :=
    leastNat A (potential P) ⟨z,sz,top _ sx,eq⟩
  have lt : potential P x < potential P u :=
    Nat.lt_of_not_ge fun e => ne (ordered_equal b e)
  have ub : potential P u ≤ potential P z := total_mono (top u su)
  obtain ⟨s⟩ := segment P z sz top (k-1) u su (by omega)
  let f : Nat → Matching n := fun a => match a with
    | 0 => x
    | a+1 => s.atIndex a
  refine ⟨⟨s.len+1,f,rfl,s.right,?_,?_,?_,?_⟩⟩
  · rintro (_ | a) h
    · exact sx
    · exact s.member a (by omega)
  · rintro (_ | a) (_ | d) le h
    · exact fun _ => Nat.le_refl _
    · have h0 := s.ordered 0 d (Nat.zero_le _) (by omega)
      rw [s.left] at h0
      exact fun i => Nat.le_trans (b i) (h0 i)
    · omega
    · exact s.ordered a d (by omega) (by omega)
  · rintro (_ | a) h
    · change x ≠ s.atIndex 0
      rw [s.left]
      exact ne
    · exact s.strict a (by omega)
  · rintro (_ | a) h
    · change ∀ y, Stable P y → Below P x y → Below P y (s.atIndex 0) →
        y = x ∨ y = s.atIndex 0
      rw [s.left]
      intro y sy low high
      by_cases l : x = y
      · exact Or.inl l.symm
      · exact Or.inr (ordered_equal high (small _ ⟨sy,low,l⟩))
    · exact s.cover a (by omega)
termination_by k
decreasing_by omega

theorem saturated (P : Profile n) (nonempty : ∃ x, Stable P x) :
    ∃ C : Chain P, ∀ k, k < C.len → C.atIndex k ≠ C.atIndex (k+1) := by
  obtain ⟨x,z,sx,sz,lo,hi⟩ := extremes P nonempty
  obtain ⟨s⟩ := segment P z sz hi (potential P z) x sx (by omega)
  have low := lo
  have high := hi
  rw [← s.left] at low
  rw [← s.right] at high
  exact ⟨⟨s.len,s.atIndex,s.member,low,high,s.ordered,s.cover⟩,s.strict⟩
#print axioms saturated
end MarriageChain
