import FiniteChain
import Size79
/- Single cyclic exchange at a stable matching cover.
   OpenAI Codex, under the author’s direction. -/
namespace MarriageChain
variable {n k : Nat} {P : Profile n}

def iter (f : Fin n → Fin n) (a : Fin n) : Nat → Fin n
  | 0 => a
  | i+1 => f (iter f a i)

theorem iter_add (f : Fin n → Fin n) (a : Fin n) (i j : Nat) :
    iter f a (i+j) = iter f (iter f a i) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iter,ih]

def next (i : Fin k) : Fin k :=
  if h : i.val+1 < k then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem next_inj (i j : Fin k) (e : next i = next j) : i = j := by
  apply Fin.ext
  unfold next at e
  split at e <;> split at e <;> have h := congrArg Fin.val e <;> dsimp at h <;> omega

/-- Every nonempty invariant subset of a finite functional graph with
    no fixed points contains a simple directed cycle. -/
theorem loop (f : Fin n → Fin n) (S : Fin n → Prop) (nonempty : ∃ i, S i)
    (closed : ∀ i, S i → S (f i)) (moves : ∀ i, S i → f i ≠ i) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ ∃ a : Fin k → Fin n,
      (∀ i, S (a i)) ∧ (∀ i j, a i = a j → i = j) ∧ ∀ i, f (a i) = a (next i) := by
  obtain ⟨b,sb⟩ := nonempty
  have stays (b) (sb : S b) (l) : S (iter f b l) := by
    induction l with
    | zero => exact sb
    | succ l ih => exact closed _ ih
  let C := fun t => 0 < t ∧ ∃ y, S y ∧ iter f y t = y
  have has : ∃ t, C t := by
    apply Classical.byContradiction
    intro h
    let p := fun i : Fin (n+1) => iter f b i.val
    have no (i j : Fin (n+1)) (lt : i.val < j.val) (e : p i = p j) : False := by
      apply h
      refine ⟨j.val-i.val, by omega, p i, stays b sb _, ?_⟩
      change iter f (iter f b i.val) _ = _
      rw [← iter_add, show i.val+(j.val-i.val) = j.val by omega]
      exact e.symm
    have inj (i j : Fin (n+1)) (e : p i = p j) : i = j := by
      have l : ¬ i.val < j.val := fun lt => no i j lt e
      have r : ¬ j.val < i.val := fun lt => no j i lt e.symm
      exact Fin.ext (by omega)
    have r := fin_size_bound p inj
    omega
  obtain ⟨k,⟨pos,y,sy,back⟩,minimal⟩ := leastNat C (fun k => k) has
  have ne : k ≠ 1 := by
    intro eq
    subst k
    exact moves _ sy back
  let a := fun i : Fin k => iter f y i.val
  have ok (i) : S (a i) := stays y sy _
  have no (i j : Fin k) (lt : i.val < j.val) (e : a i = a j) : False := by
    have c : C (j.val-i.val) := by
      refine ⟨by omega,a i,ok i,?_⟩
      change iter f (iter f y i.val) _ = _
      rw [← iter_add,show i.val+(j.val-i.val)=j.val by omega]
      exact e.symm
    have le : k ≤ j.val-i.val := minimal _ c
    omega
  have inj (i j : Fin k) (e : a i = a j) : i = j := by
    have l : ¬ i.val < j.val := fun lt => no i j lt e
    have r : ¬ j.val < i.val := fun lt => no j i lt e.symm
    exact Fin.ext (by omega)
  refine ⟨k,by omega,fin_size_bound a inj,a,ok,inj,?_⟩
  intro i
  change iter f y (i.val+1) = iter f y (next i).val
  unfold next
  split
  · rfl
  · rw [show i.val+1=k by omega]
    exact back

def Willing (P : Profile n) (x : Matching n) (i j : Fin n) :=
  P.men i (x i) < P.men i (x j) ∧ P.women (x j) i < P.women (x j) j

def Pointer (P : Profile n) (x : Matching n) (i j : Fin n) :=
  Willing P x i j ∧ ∀ a, Willing P x i a → P.men i (x j) ≤ P.men i (x a)

theorem pointer {x y : Matching n} (sx : Stable P x) (sy : Stable P y)
    (b : Below P x y) (i) (ne : x i ≠ y i) :
    ∃ j, Pointer P x i j ∧ x j ≠ y j ∧ P.men i (x j) ≤ P.men i (y i) := by
  obtain ⟨h,e⟩ := sx.1.2 (y i)
  have below : P.men i (x i) < P.men i (y i) :=
    Nat.lt_of_le_of_ne (b i) (fun t => ne (P.strictM i _ _ t))
  have possible : Willing P x i h := by
    have g := opposite sy b e
    have strict : P.women (x h) i ≠ P.women (x h) h := by
      intro q
      have t := P.strictW _ _ _ q
      exact ne ((congrArg x t).trans e)
    exact ⟨by rw [e]; exact below, Nat.lt_of_le_of_ne g strict⟩
  obtain ⟨j,w,least⟩ := leastNat (Willing P x i) (fun j => P.men i (x j)) ⟨h,possible⟩
  have le := least h possible
  rw [e] at le
  refine ⟨j,⟨w,least⟩,?_,le⟩
  intro fixed
  have diff : P.men i (x j) ≠ P.men i (y i) := by
    intro eq
    have t := sy.1.1 j i (fixed.symm.trans (P.strictM _ _ _ eq))
    subst j
    exact Nat.lt_irrefl _ w.1
  have lt := Nat.lt_of_le_of_ne le diff
  have ww := w.2
  rw [fixed] at lt ww
  exact sy.2 i j ⟨lt,ww⟩

#print axioms loop
#print axioms pointer

def SingleCycle (x y : Matching n) :=
  ∃ k, 2 ≤ k ∧ k ≤ n ∧ ∃ a : Fin k → Fin n,
      (∀ i j, a i = a j → i = j) ∧
      (∀ i, y (a i) = x (a (next i))) ∧
      ∀ m, x m ≠ y m ↔ ∃ i, a i = m

theorem cover_cycle {x y : Matching n} (sx : Stable P x) (sy : Stable P y)
    (b : Below P x y) (ne : x ≠ y)
    (cover : ∀ z, Stable P z → Below P x z → Below P z y → z = x ∨ z = y) :
    SingleCycle x y := by
  classical
  let S := fun i => x i ≠ y i
  have nonempty : ∃ i, S i := by
    apply Classical.byContradiction
    intro h
    exact ne (funext fun i => Classical.byContradiction fun d => h ⟨i,d⟩)
  let f : Fin n → Fin n := fun i =>
    if h : S i then Classical.choose (pointer sx sy b i h) else i
  have spec (i) (h : S i) :
      Pointer P x i (f i) ∧ S (f i) ∧ P.men i (x (f i)) ≤ P.men i (y i) := by
    unfold f
    rw [dif_pos h]
    exact Classical.choose_spec (pointer sx sy b i h)
  have moves (i) (h : S i) : f i ≠ i := by
    intro e
    have c := (spec i h).1.1.1
    rw [e] at c
    exact Nat.lt_irrefl _ c
  obtain ⟨k,hk,kn,a,active,one,step⟩ :=
    loop f S nonempty (fun i h => (spec i h).2.1) moves
  let A := fun m => ∃ i, a i = m
  have inS (i) (h : A i) : S i := by
    obtain ⟨l,rfl⟩ := h
    exact active l
  let r := fun i => if A i then f i else i
  have yes (i) (h : A i) : r i = f i := if_pos h
  have no (i) (h : ¬ A i) : r i = i := if_neg h
  have rewrite (i) : r (a i) = a (next i) := (yes _ ⟨i,rfl⟩).trans (step i)
  have closed (i) (h : A i) : A (r i) := by
    obtain ⟨l,rfl⟩ := h
    exact ⟨next l,(rewrite l).symm⟩
  have inj (i j) (e : r i = r j) : i = j := by
    by_cases u : A i
    · by_cases v : A j
      · obtain ⟨p,rfl⟩ := u
        obtain ⟨q,rfl⟩ := v
        rw [rewrite,rewrite] at e
        exact congrArg a (next_inj _ _ (one _ _ e))
      · have h := closed _ u
        rw [e,no j v] at h
        exact False.elim (v h)
    · by_cases v : A j
      · have h := closed _ v
        rw [←e,no i u] at h
        exact False.elim (u h)
      · rw [no i u,no j v] at e
        exact e
  let z := fun i => x (r i)
  have zInj (i j) (e : z i = z j) : i = j := inj _ _ (sx.1.1 _ _ e)
  have chosen (i) (h : A i) : Pointer P x i (r i) ∧ rank P z i ≤ rank P y i := by
    change Pointer P x i (r i) ∧ P.men i (x (r i)) ≤ _
    rw [yes i h]
    exact ⟨(spec i (inS i h)).1,(spec i (inS i h)).2.2⟩
  have left (i) (h : ¬ A i) : z i = x i := congrArg x (no i h)
  have low : Below P x z := by
    intro i
    by_cases h : A i
    · exact Nat.le_of_lt (chosen i h).1.1.1
    · unfold rank
      rw [left i h]
      exact Nat.le_refl _
  have high : Below P z y := by
    intro i
    by_cases h : A i
    · exact (chosen i h).2
    · unfold rank
      rw [left i h]
      exact b i
  have improved (j) : P.women (z j) j ≤ P.women (z j) (r j) := by
    by_cases h : A j
    · exact Nat.le_of_lt (chosen j h).1.1.2
    · rw [no j h]
      exact Nat.le_refl _
  have stable : Stable P z := by
    refine ⟨⟨zInj,onto_of_one zInj⟩,?_⟩
    intro i j
    rintro ⟨wants,accepts⟩
    have better : P.women (x (r j)) i < P.women (x (r j)) (r j) :=
      Nat.lt_of_lt_of_le accepts (improved j)
    have unavailable : ¬ P.men i (x (r j)) < P.men i (x i) :=
      fun h => sx.2 i (r j) ⟨h,better⟩
    have diff : P.men i (x i) ≠ P.men i (x (r j)) := by
      intro eq
      have fixed := sx.1.1 i (r j) (P.strictM _ _ _ eq)
      rw [fixed] at better
      exact Nat.lt_irrefl _ better
    have less := Nat.lt_of_le_of_ne (Nat.le_of_not_lt unavailable) diff
    by_cases h : A i
    · have best := (chosen i h).1.2 (r j) ⟨less,better⟩
      exact Nat.not_le_of_lt wants best
    · rw [left i h] at wants
      exact unavailable wants
  have changed (i) (h : A i) : x i ≠ z i :=
    fun eq => (moves i (inS i h)) ((yes i h).symm.trans (sx.1.1 _ _ eq.symm))
  have eq : z = y := by
    rcases cover z stable low high with equal | equal
    · let j : Fin k := ⟨0,by omega⟩
      exact False.elim (changed (a j) ⟨j,rfl⟩ (congrFun equal.symm (a j)))
    · exact equal
  rw [← eq]
  refine ⟨k,hk,kn,a,one,fun i => congrArg x (rewrite i),?_⟩
  intro i
  constructor
  · intro h
    exact Classical.byContradiction fun u => h (left i u).symm
  · exact changed i

theorem chain_cycles (P : Profile n) (nonempty : ∃ x, Stable P x) :
    ∃ C : Chain P, ∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1)) := by
  obtain ⟨C,strict⟩ := saturated P nonempty
  refine ⟨C,?_⟩
  intro k hk
  exact cover_cycle (C.member _ (by omega)) (C.member (k+1) hk)
    (C.ordered _ _ (by omega) hk) (strict k hk) (C.cover k hk)

#print axioms cover_cycle
#print axioms chain_cycles
end MarriageChain
