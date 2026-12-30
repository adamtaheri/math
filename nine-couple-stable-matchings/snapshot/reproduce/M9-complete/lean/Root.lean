import FilterCount

/-!
# Nine-by-nine stable marriage, reduction to finite walks of permutations

The walk predicates below use no preference tables. The numerical walk bounds
in the last theorems are explicit hypotheses. No external file is trusted and
no search is claimed as part of this proof.
-/
namespace MarriageChain.Nine
open Classical
noncomputable section

/-- Only the first len+1 permutations matter. Later times are constant
    so that every admissible walk has a unique extension. -/
structure Walk where
  len : Nat
  x : Nat → Matching 9

def moves (W : Walk) (k : Nat) (i : Fin 9) := W.x k i ≠ W.x (k+1) i

def incidence (W : Walk) (p : Fin 9 × Nat) := p.2 < W.len ∧ moves W p.2 p.1

def score (W : Walk) := h (moves W) W.len (fun _ => True)

/-- Each move is a single cycle of distinct participants of length 2 to 9.
    The incoming partner has not appeared at any earlier time for that man.
    Cost counts all (man, move) incidences exactly once. -/
structure Legal (W : Walk) (cost : Nat) : Prop where
  start : W.x 0 = id
  constant : ∀ k, W.len ≤ k → W.x k = W.x W.len
  permutations : ∀ k, Perfect (W.x k)
  cycles : ∀ k, k < W.len → SingleCycle (W.x k) (W.x (k+1))
  fresh : ∀ k, k < W.len → ∀ i, moves W k i → ∀ j, j ≤ k → W.x j i ≠ W.x (k+1) i
  exactCost : Enumerates (incidence W) cost
  short : 2 * W.len ≤ cost
  ceiling : cost ≤ 72

/-- The finite search obligation for exactly t changes of partner. -/
def WalkBound (t b : Nat) := ∀ W, Legal W t → score W ≤ b

/-- An injection into a predicate of enumerated size b gives a bound on a. -/
theorem into_enum {α : Type} {p : α → Prop} {a b : Nat}
    (size : Enumerates p b) (f : Fin a → α)
    (hf : ∀ i, p (f i)) (inj : ∀ i j, f i = f j → i = j) : a ≤ b := by
  obtain ⟨g,_,_,all⟩ := size
  let e i := choose (all (f i) (hf i))
  have eq (i) : g (e i) = f i := choose_spec (all (f i) (hf i))
  apply fin_size_bound e
  intro i j he
  apply inj
  rw [← eq i, ← eq j, he]

theorem pair_bound {P : Profile 9} {m : Nat} (pairs : Enumerates (HasPair P) m) :
    m ≤ 81 := by
  obtain ⟨f,_,one,_⟩ := pairs
  let e : Fin m → Fin 81 := fun i => ⟨9 * (f i).1.val + (f i).2.val, by omega⟩
  apply fin_size_bound e
  intro i j h
  have eq : 9 * (f i).1.val + (f i).2.val = 9 * (f j).1.val + (f j).2.val :=
    congrArg Fin.val h
  exact one i j (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Two distinct incidences per step suffice for the length bound. -/
theorem length_bound {W : Walk} {t : Nat} (cost : Enumerates (incidence W) t)
    (cyc : ∀ k, k < W.len → SingleCycle (W.x k) (W.x (k+1))) : 2 * W.len ≤ t := by
  have two (k : Fin W.len) : ∃ a b, a ≠ b ∧ moves W k.val a ∧ moves W k.val b := by
    obtain ⟨m,hm,_,f,one,_,diff⟩ := cyc k.val k.isLt
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨1,by omega⟩
    refine ⟨f a,f b,?_,(diff _).mpr ⟨a,rfl⟩,(diff _).mpr ⟨b,rfl⟩⟩
    intro e
    have d : (0 : Nat) = 1 := congrArg Fin.val (one _ _ e)
    omega
  let a (k) := choose (two k)
  let b (k) := choose (choose_spec (two k))
  have spec (k) : a k ≠ b k ∧ moves W k.val (a k) ∧ moves W k.val (b k) :=
    choose_spec (choose_spec (two k))
  let f (i : Fin (2 * W.len)) : Fin 9 × Nat :=
    if h : i.val < W.len then (a ⟨i.val,h⟩,i.val)
    else (b ⟨i.val - W.len,by omega⟩,i.val - W.len)
  apply into_enum cost f
  · intro i
    unfold f
    split
    · rename_i hi
      exact ⟨hi,(spec ⟨i.val,hi⟩).2.1⟩
    · exact ⟨by dsimp; omega,(spec ⟨i.val - W.len,by omega⟩).2.2⟩
  · intro i j e
    unfold f at e
    split at e <;> split at e <;> have q := congrArg Prod.snd e <;> dsimp at q
    · exact Fin.ext (by omega)
    · rename_i hi hj
      have h : (⟨i.val,hi⟩ : Fin W.len) = ⟨j.val - W.len,by omega⟩ := Fin.ext q
      exact False.elim ((spec _).1 ((congrArg Prod.fst e).trans (congrArg b h.symm)))
    · rename_i hi hj
      have h : (⟨j.val,hj⟩ : Fin W.len) = ⟨i.val - W.len,by omega⟩ := Fin.ext q.symm
      exact False.elim ((spec _).1 ((congrArg Prod.fst e.symm).trans (congrArg b h.symm)))
    · exact Fin.ext (by omega)

theorem score_congr {A B : Nat → Domain 9} {t : Nat}
    (same : ∀ k, k < t → A k = B k) (D : Domain 9) :
    h A t D = h B t D := by
  induction t generalizing D with
  | zero => rfl
  | succ t ih =>
    have recEq := ih (fun k hk => same k (by omega))
    rw [h,h,same t (by omega),recEq,recEq D]

variable {P : Profile 9}

/-- Relabel women by their initial husbands. The score and cost stay unchanged. -/
theorem normalize (C : Chain P) {t : Nat}
    (cost : Enumerates (Participation C) t)
    (cycles : ∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1))) :
    ∃ W : Walk, Legal W t ∧ score W = fullCount C := by
  have initial := (C.member 0 (Nat.zero_le _)).1
  let g : Fin 9 → Fin 9 := fun w => choose (initial.2 w)
  have right (w) : C.atIndex 0 (g w) = w := choose_spec (initial.2 w)
  have left (i) : g (C.atIndex 0 i) = i := initial.1 _ _ (right _)
  have one (i j) (eq : g i = g j) : i = j :=
    (right i).symm.trans ((congrArg (C.atIndex 0) eq).trans (right j))
  let W : Walk := ⟨C.len,fun k i => g (C.atIndex (min k C.len) i)⟩
  have value (k) (hk : k ≤ C.len) (i) : W.x k i = g (C.atIndex k i) := by
    change g (C.atIndex (min k C.len) i) = _
    rw [Nat.min_eq_left hk]
  have same (k) (hk : k < C.len) (i) : moves W k i ↔ Changed C k i := by
    unfold moves
    rw [value k (by omega),value (k+1) hk]
    constructor
    · intro ne
      exact Nat.lt_of_le_of_ne (C.ordered k (k+1) (by omega) hk i)
        (fun eq => ne (congrArg g (P.strictM i _ _ eq)))
    · intro change eq
      have q := one _ _ eq
      unfold Changed rank at change
      rw [q] at change
      exact Nat.lt_irrefl _ change
  have eq : incidence W = Participation C := by
    funext p
    apply propext
    exact ⟨fun h => ⟨h.1,(same _ h.1 _).mp h.2⟩,fun h => ⟨h.1,(same _ h.1 _).mpr h.2⟩⟩
  have ec : Enumerates (incidence W) t := eq.symm ▸ cost
  have cyc (k) (hk : k < W.len) : SingleCycle (W.x k) (W.x (k+1)) := by
    change k < C.len at hk
    obtain ⟨m,hm,mn,f,inj,step,diff⟩ := cycles k hk
    refine ⟨m,hm,mn,f,inj,?_,?_⟩
    · intro i
      rw [value k (by omega),value (k+1) hk,step i]
    · intro i
      rw [value k (by omega),value (k+1) hk,← diff i]
      exact ⟨fun ne e => ne (congrArg g e),fun ne e => ne (one _ _ e)⟩
  have bound := pair_bound (size_pairs C cost)
  refine ⟨W,⟨?_,?_,?_,cyc,?_,ec,length_bound ec cyc,by omega⟩,?_⟩
  · exact funext fun i => (value 0 (Nat.zero_le _) i).trans (left i)
  · intro k hk
    change C.len ≤ k at hk
    change (fun i => g (C.atIndex (min k C.len) i)) =
      (fun i => g (C.atIndex (min C.len C.len) i))
    rw [Nat.min_eq_right hk,Nat.min_self]
  · intro k
    have perm := (C.member (min k C.len) (Nat.min_le_right _ _)).1
    constructor
    · intro i j e
      exact perm.1 _ _ (one _ _ e)
    · intro j
      obtain ⟨i,hi⟩ := perm.2 (C.atIndex 0 j)
      exact ⟨i,(congrArg g hi).trans (left j)⟩
  · intro k hk i move j hj
    change k < C.len at hk
    rw [value j (by omega),value (k+1) hk]
    have new : Entry C i (k+1) := ⟨hk,.inr ⟨k,rfl,(same k hk i).mp move⟩⟩
    exact fun e => entry_new C i new (by omega : j < k+1) (one _ _ e)
  · exact score_congr (t := C.len)
      (fun k hk => funext fun i => propext (same k hk i)) _

/-- One normalized walk works simultaneously for all injective stable
    families of the profile. The cost is its number of stable pairs minus 9. -/
theorem reduction (P : Profile 9) (existsStable : ∃ x, Stable P x) :
    ∃ t W, Legal W t ∧ W.len ≤ 36 ∧ Enumerates (HasPair P) (9+t) ∧
      ∀ a, ∀ family : Fin a → Matching 9, (∀ i, Stable P (family i)) →
        (∀ i j, family i = family j → i = j) → a ≤ score W := by
  obtain ⟨C,cyc⟩ := chain_cycles P existsStable
  obtain ⟨t,cost⟩ := finite_participation C
  obtain ⟨W,hw,eq⟩ := normalize C cost cyc
  have sh := hw.short
  have top := hw.ceiling
  refine ⟨t,W,hw,by omega,size_pairs C cost,?_⟩
  intro a family good one
  rw [eq]
  exact family_le C family good one

/-- Bounds at a fixed pair count transfer with exactly the indicated cost. -/
theorem bound_at_pairs {t b a : Nat}
    (bound : WalkBound t b) (pairs : Enumerates (HasPair P) (9+t))
    (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (one : ∀ i j, family i = family j → i = j) : a ≤ b := by
  by_cases pos : 0 < a
  · obtain ⟨k,W,hw,_,size,le⟩ := reduction P ⟨_,good ⟨0,pos⟩⟩
    have hk := enum_le size pairs
    have ht := enum_le pairs size
    have eq : k = t := by omega
    subst k
    exact Nat.le_trans (le a family good one) (bound W hw)
  · omega

/-- If the through-70 exclusion holds, any improvement on 420 has either
    80 or 81 stable pairs and a normalized walk at the corresponding cost. -/
theorem remaining {a : Nat} (low : ∀ t, t ≤ 70 → WalkBound t 420)
    (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (one : ∀ i j, family i = family j → i = j) (hit : 420 < a) :
    ∃ W, a ≤ score W ∧ W.len ≤ 36 ∧
      ((Legal W 71 ∧ Enumerates (HasPair P) 80) ∨
       (Legal W 72 ∧ Enumerates (HasPair P) 81)) := by
  obtain ⟨t,W,hw,sh,size,le⟩ := reduction P ⟨_,good ⟨0,by omega⟩⟩
  have step := le a family good one
  have big : ¬t ≤ 70 := fun h => Nat.not_le_of_lt hit (Nat.le_trans step (low t h W hw))
  have top := hw.ceiling
  refine ⟨W,step,sh,?_⟩
  rcases (show t = 71 ∨ t = 72 by omega) with rfl | rfl
  · exact .inl ⟨hw,size⟩
  · exact .inr ⟨hw,size⟩

/-- The statement that no complete strict profile admits b+1 distinct
    stable perfect matchings, expressed for arbitrary family sizes. -/
def Upper (b : Nat) :=
  ∀ (P : Profile 9) (a : Nat) (family : Fin a → Matching 9),
    (∀ i, Stable P (family i)) → (∀ i j, family i = family j → i = j) → a ≤ b

theorem three_cases {b c d : Nat} (low : ∀ t, t ≤ 70 → WalkBound t b)
    (at80 : WalkBound 71 c) (at81 : WalkBound 72 d) :
    Upper (max b (max c d)) := by
  intro P a family good one
  by_cases pos : 0 < a
  · obtain ⟨t,W,hw,_,_,le⟩ := reduction P ⟨_,good ⟨0,pos⟩⟩
    apply Nat.le_trans (le a family good one)
    have top := hw.ceiling
    rcases (show t ≤ 70 ∨ t = 71 ∨ t = 72 by omega) with h | rfl | rfl
    · have z := low t h W hw
      omega
    · have z := at80 W hw
      omega
    · have z := at81 W hw
      omega
  · omega

theorem upper450 (low : ∀ t, t ≤ 70 → WalkBound t 420)
    (at80 : WalkBound 71 444) (at81 : WalkBound 72 450) : Upper 450 :=
  three_cases low at80 at81

theorem upper420 (low : ∀ t, t ≤ 70 → WalkBound t 420)
    (at80 : WalkBound 71 420) (at81 : WalkBound 72 420) : Upper 420 :=
  three_cases low at80 at81

/-- The base-nine code only serves to prove existence of an enumeration.
    Its digits record the partner of each successive man. -/
def digits : {n : Nat} → (Fin n → Fin 9) → Nat
  | 0, _ => 0
  | n+1, f => 9 * digits (fun i => f i.castSucc) + (f (Fin.last n)).val

theorem digits_bound {n : Nat} (f : Fin n → Fin 9) : digits f < 9^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have q := ih (fun i => f i.castSucc)
    rw [digits,Nat.pow_succ]
    omega

theorem digits_inj {n : Nat} (f g : Fin n → Fin 9) (eq : digits f = digits g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [digits,digits] at eq
    have bot := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (by omega)
    funext i
    by_cases h : i.val = n
    · rw [show i = Fin.last n from Fin.ext h]
      exact Fin.ext (by omega)
    · let j : Fin n := ⟨i.val,by omega⟩
      rw [show i = j.castSucc from Fin.ext rfl]
      exact congrFun bot j

theorem finite_stable (P : Profile 9) : ∃ a, Enumerates (Stable P) a :=
  finite_code digits (9^9) (Stable P) (fun f g _ _ => digits_inj f g) (fun f _ => digits_bound f)

theorem upper_iff_enumerated {b : Nat} :
    Upper b ↔ ∀ P : Profile 9, ∃ a, Enumerates (Stable P) a ∧ a ≤ b := by
  constructor
  · intro upper P
    obtain ⟨a,f,ok,one,all⟩ := finite_stable P
    exact ⟨a,⟨f,ok,one,all⟩,upper P a f ok one⟩
  · intro all P a f good inj
    obtain ⟨k,size,le⟩ := all P
    exact Nat.le_trans (into_enum size f good inj) le

/-- Explicit finite cardinality form of the conditional upper bound. -/
theorem all_profiles (low : ∀ t, t ≤ 70 → WalkBound t 420)
    (at80 : WalkBound 71 420) (at81 : WalkBound 72 420) :
    ∀ P : Profile 9, ∃ a, Enumerates (Stable P) a ∧ a ≤ 420 :=
  upper_iff_enumerated.mp (upper420 low at80 at81)


open MarriageUpper

/-- Connect the abstract checked-table route to each cost case. The path
    bridge and residual exclusion, like the table inequalities themselves,
    are hypotheses of this theorem. It suffices to cover walks above b. -/
theorem bound_of_table {t b : Nat} {X I : Type} (S : System X I) (D : System.Table X I)
    (valid : S.Valid) (checked : S.Checked D (b+1) t)
    (bridge : ∀ W, Legal W t → b < score W →
      ∃ x z, D.cost z = t ∧ Path S.edge x z ∧ S.covered D x ∧
        score W ≤ S.score z ∧ (∀ w, ¬ S.Admits D (b+1) t x z w)) :
    WalkBound t b := by
  intro W legal
  apply Nat.le_of_not_lt
  intro hit
  obtain ⟨x,z,cost,path,root,le,none⟩ := bridge W legal hit
  obtain ⟨_,_,continuation⟩ := S.necessary D valid checked path cost (Nat.le_trans hit le)
  obtain ⟨w,admits,_⟩ := continuation root
  exact none w admits

#print axioms normalize
#print axioms reduction
#print axioms bound_at_pairs
#print axioms remaining
#print axioms three_cases
#print axioms upper450
#print axioms upper420
#print axioms all_profiles
#print axioms bound_of_table

end
end MarriageChain.Nine
