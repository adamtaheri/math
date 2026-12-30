import Root
/- Auxiliary proof, OpenAI Codex. Numeric compression of history rows.
   The symbols h, Fits, Nine.score and MarriageUpper.dot are the candidate's. -/
namespace MarriageChain.Grouped
open Classical MarriageUpper
noncomputable section
variable {n : Nat} (H : Nat → Domain n)

def latest : Nat → Fin n → Nat
  | 0, _ => 0
  | t+1, i => if H t i then t+1 else latest t i

theorem latest_bound (t : Nat) (i : Fin n) : latest H t i ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih => rw [latest]; split <;> omega

/-- Old group i can be used iff all of its destination groups are present. -/
def whole (t : Nat) (D : Domain n) : Domain n :=
  fun i => ∀ j, latest H t j = latest H t i → D j

theorem whole_sub (t : Nat) (D : Domain n) (i : Fin n) (d : whole H t D i) : D i :=
  d i rfl

theorem whole_inc (t : Nat) (D : Domain n) :
    includes (whole H (t+1) D) (H t) ↔ includes D (H t) := by
  constructor
  · intro a i b
    exact whole_sub H _ _ _ (a i b)
  · intro a i hi j e
    apply a
    rw [latest,latest,if_pos hi] at e
    apply Classical.byContradiction
    intro h
    rw [if_neg h] at e
    have := latest_bound H t j
    omega

theorem old_omit (t : Nat) (D : Domain n) :
    whole H t (avoid (whole H (t+1) D) (H t)) = whole H t (avoid D (H t)) := by
  funext i
  apply propext
  constructor
  · intro a j e
    exact ⟨whole_sub H _ _ _ (a j e).1,(a j e).2⟩
  · intro a j e
    have hj := (a j e).2
    refine ⟨?_, hj⟩
    intro k f
    rw [latest,latest,if_neg hj] at f
    split at f
    · have := latest_bound H t j
      omega
    · exact (a k (f.trans e)).1

theorem old_include (t : Nat) (D : Domain n) (inc : includes D (H t)) :
    whole H t (whole H (t+1) D) = whole H t D := by
  funext i
  apply propext
  constructor
  · intro a j e
    exact whole_sub H _ _ _ (a j e)
  · intro a j e k f
    by_cases hk : H t k
    · exact inc _ hk
    rw [latest,latest,if_neg hk] at f
    split at f
    · have := latest_bound H t k
      omega
    · exact a k (f.trans e)

/-- Rounding the argument down loses no supported filters, even for
    an arbitrary event list, including the initial single untouched group. -/
theorem rounded (t : Nat) (D : Domain n) : h H t D = h H t (whole H t D) := by
  induction t generalizing D with
  | zero => rfl
  | succ t ih =>
    rw [h,h,whole_inc]
    have om : h H t (avoid D (H t)) = h H t (avoid (whole H (t+1) D) (H t)) := by
      rw [ih (avoid D _), ih (avoid (whole _ _ _) _), old_omit]
    rw [om]
    split
    · rename_i inc
      rw [ih D,ih (whole H (t+1) D),old_include H t D inc]
    · rfl

/-- The row is a multiset. Gates are listed latest first. -/
def row (t : Nat) : List (Domain n) → Domain n → List (Domain n)
  | [], D => [whole H t D]
  | A :: L, D => row t L (avoid D A) ++ (if includes D A then row t L D else [])

def back (t : Nat) : Nat → List (Domain n)
  | 0 => []
  | k+1 => H (t+k) :: back t k

theorem transfer (t k : Nat) (D : Domain n) :
    h H (t+k) D = dot (h H t) (row H t (back H t k) D) := by
  induction k generalizing D with
  | zero => exact rounded H t D
  | succ k ih =>
    rw [Nat.add_succ, h, back, row, dot_append, ih]
    split
    · rw [ih D]
    · rfl

def full : Domain n := fun _ => True
def lacksTwo (D : Domain n) := ∃ i j, i ≠ j ∧ ¬D i ∧ ¬D j
def two (A : Domain n) := ∃ i j, i ≠ j ∧ A i ∧ A j

theorem smaller (t : Nat) (L : List (Domain n)) (D : Domain n)
    (E : Domain n) (he : E ∈ row H t L D) : includes D E := by
  induction L generalizing D with
  | nil =>
    simp only [row,List.mem_singleton] at he
    subst E
    exact whole_sub H _ _
  | cons A L ih =>
    rw [row,List.mem_append] at he
    cases he with
    | inl h => exact fun i x => (ih _ h i x).1
    | inr h =>
      split at h
      · exact ih _ h
      · contradiction

theorem full_row (t : Nat) (L : List (Domain n)) (ok : ∀ A ∈ L, two A) :
    ∃ extra, row H t L full = extra ++ [full] ∧ ∀ E ∈ extra, lacksTwo E := by
  induction L with
  | nil =>
    have r : whole H t full = full := by
      funext i
      exact propext ⟨fun _ => trivial, fun _ _ _ => trivial⟩
    exact ⟨[],by simp [row,r],by simp⟩
  | cons A L ih =>
    obtain ⟨tail,eq,small⟩ := ih (fun B b => ok B (List.mem_cons_of_mem _ b))
    refine ⟨row H t L (avoid full A) ++ tail, ?_, ?_⟩
    · rw [row, if_pos (show includes full A from fun _ _ => trivial),eq,List.append_assoc]
    intro E mem
    cases List.mem_append.mp mem with
    | inr h => exact small E h
    | inl h =>
      obtain ⟨i,j,ne,hi,hj⟩ := ok A (by simp)
      have sub := smaller H t L _ _ h
      exact ⟨i,j,ne,fun x => (sub _ x).2 hi,fun x => (sub _ x).2 hj⟩


theorem back_mem (t k : Nat) (A : Domain n) (ha : A ∈ back H t k) :
    ∃ j, j < t+k ∧ A = H j := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [back,List.mem_cons] at ha
    cases ha with
    | inl q => exact ⟨t+k,by omega,q⟩
    | inr q =>
      obtain ⟨j,b,e⟩ := ih q
      exact ⟨j,by omega,e⟩

open Nine
theorem live_row {W : Walk} {c : Nat} (ok : Legal W c) (t k : Nat)
    (le : t+k ≤ W.len) :
    ∃ extra, (∀ D ∈ extra, lacksTwo D) ∧
        h (moves W) (t+k) full = dot (h (moves W) t) extra + h (moves W) t full := by
  have good (A) (a : A ∈ back (moves W) t k) : two A := by
    obtain ⟨j,lt,rfl⟩ := back_mem _ _ _ _ a
    obtain ⟨m,lower,_,f,inj,_,mem⟩ := ok.cycles j (by omega)
    let i : Fin m := ⟨0, by omega⟩
    let l : Fin m := ⟨1, by omega⟩
    exact ⟨f i,f l,fun e => Nat.zero_ne_one (congrArg Fin.val (inj _ _ e)),
      (mem _).mpr ⟨i,rfl⟩, (mem _).mpr ⟨l,rfl⟩⟩
  obtain ⟨a,r,b⟩ := full_row (moves W) t _ good
  refine ⟨a,b,?_⟩
  rw [transfer,r,dot_append]
  rfl

/- Independent event weights, e.g. the number of participating men. -/
variable (w : Nat → Nat)
def charge (S : Nat → Prop) : Nat → Nat
  | 0 => 0
  | t+1 => charge S t + if S t then w t else 0

def cost : Nat → Domain n → Nat
  | 0, _ => 0
  | t+1, D => if includes D (H t) then cost t D + w t
               else cost t (avoid D (H t))

theorem charge_le (t : Nat) (D : Domain n) (S : Nat → Prop)
    (hs : Fits H S t D) : charge w S t ≤ cost H w t D := by
  induction t generalizing D with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    rw [charge,cost]
    by_cases inc : includes D (H t)
    · rw [if_pos inc]
      have := ih D (restriction hs)
      split <;> omega
    · have no : ¬S t := fun yes => inc (fun i h => (hs t (by omega) yes i h).1)
      rw [if_neg inc,if_neg no,Nat.add_zero]
      exact ih _ (omission hs no)

theorem charge_attained (t : Nat) (D : Domain n) :
    ∃ S, Fits H S t D ∧ charge w S t = cost H w t D := by
  have agree (S T : Nat → Prop) (a : Nat) (same : ∀ j, j < a → (S j ↔ T j)) :
      charge w S a = charge w T a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [charge,charge,ih (fun j l => same j (by omega)), same a (by omega)]
  induction t generalizing D with
  | zero => exact ⟨fun _ => False,fun _ _ b => False.elim b,rfl⟩
  | succ t ih =>
    by_cases inc : includes D (H t)
    · obtain ⟨S,s,e⟩ := ih D
      let T := fun k => k = t ∨ S k
      refine ⟨T,?_,?_⟩
      · intro k lt sel i hh
        by_cases kt : k = t
        · subst k
          exact ⟨inc _ hh, fun j l u => False.elim (by omega)⟩
        obtain ⟨d,r⟩ := s k (by omega) (sel.resolve_left kt) i hh
        refine ⟨d,?_⟩
        intro j l u h
        by_cases jt : j = t
        · exact Or.inl jt
        exact Or.inr (r j l (by omega) h)
      · have a := agree T S t (by intro j l; simp [T, Nat.ne_of_lt l])
        rw [charge,cost,if_pos inc,if_pos (show T t from Or.inl rfl),a,e]
    · obtain ⟨S,s,e⟩ := ih (avoid D (H t))
      let T := fun k => k < t ∧ S k
      refine ⟨T,?_,?_⟩
      · intro k lt sel i hh
        obtain ⟨⟨d,no⟩,r⟩ := s k sel.1 sel.2 i hh
        refine ⟨d,?_⟩
        intro j l u h
        by_cases jt : j = t
        · subst j
          exact False.elim (no h)
        exact ⟨by omega,r j l (by omega) h⟩
      · have a := agree T S t (by intro j l; simp [T,l])
        rw [charge,cost,if_neg inc,if_neg (show ¬T t from fun x => Nat.lt_irrefl t x.1),a,e,Nat.add_zero]

theorem cost_rounded (t : Nat) (D : Domain n) :
    cost H w t D = cost H w t (whole H t D) := by
  induction t generalizing D with
  | zero => rfl
  | succ t ih =>
    rw [cost,cost,whole_inc]
    split
    · rename_i inc
      rw [ih D,ih (whole H (t+1) D),old_include H t D inc]
    · rw [ih (avoid D _), ih (avoid (whole _ _ _) _), old_omit]


def apart (D A : Domain n) := ∀ i, D i → ¬A i
def blocks (D : Domain n) (L : List (Domain n)) :=
  ∀ A ∈ L, includes D A ∨ apart D A

theorem untouched {D A : Domain n} (e : apart D A) : avoid D A = D := by
  funext i
  exact propext ⟨fun x => x.1,fun x => ⟨x,e i x⟩⟩

def carry (t : Nat) (D : Domain n) : Nat → Nat
  | 0 => 0
  | k+1 => carry t D k + if includes D (H (t+k)) then w (t+k) else 0

/-- On unions of destination groups the cost calculation only needs
    the old whole groups plus the weights of included gates. -/
theorem layer_cost (t k : Nat) (D : Domain n) (good : blocks D (back H t k)) :
    cost H w (t+k) D = cost H w t (whole H t D) + carry H w t D k := by
  induction k with
  | zero => exact cost_rounded H w t D
  | succ k ih =>
    rw [back] at good
    have tail := ih (fun A a => good A (List.mem_cons_of_mem _ a))
    rw [Nat.add_succ,cost,carry]
    split
    · rw [tail,Nat.add_assoc]
    · rename_i miss
      have no := (good (H (t+k)) (by simp)).resolve_left miss
      rw [untouched no,tail,Nat.add_zero]

/-- Binary submask expansion. 'keep' remains the original destination
    membership test. 'arg' loses only omitted gates. -/
def submasks (t : Nat) (keep : Domain n) : List (Domain n) → Domain n → List (Domain n)
  | [], arg => [whole H t arg]
  | A :: L, arg => if includes keep A
      then submasks t keep L (avoid arg A) ++ submasks t keep L arg
      else submasks t keep L arg

theorem layer_row (t : Nat) (L : List (Domain n)) (keep arg : Domain n)
    (good : blocks keep L) (pw : L.Pairwise apart)
    (same : ∀ A ∈ L, ∀ i, A i → (arg i ↔ keep i)) :
    row H t L arg = submasks H t keep L arg := by
  induction L generalizing arg with
  | nil => rfl
  | cons A L ih =>
    have tail : blocks keep L := fun B b => good B (List.mem_cons_of_mem _ b)
    obtain ⟨disjoint,pair⟩ := List.pairwise_cons.mp pw
    have atA := same A (by simp)
    have test : includes arg A ↔ includes keep A :=
      ⟨fun e i h => (atA i h).mp (e i h),fun e i h => (atA i h).mpr (e i h)⟩
    have rest := fun B (b : B ∈ L) => same B (List.mem_cons_of_mem _ b)
    rw [row,submasks,test]
    split
    · rw [ih arg tail pair rest]
      have om : ∀ B ∈ L, ∀ i, B i → (avoid arg A i ↔ keep i) := by
        intro B b i bi
        exact ⟨fun h => (rest B b i bi).mp h.1,
          fun h => ⟨(rest B b i bi).mpr h,fun ai => disjoint B b i ai bi⟩⟩
      rw [ih _ tail pair om]
    · rename_i miss
      have no := (good A (by simp)).resolve_left miss
      have untouchedA : apart arg A := fun i hi ai => no i ((atA i ai).mp hi) ai
      rw [untouched untouchedA,List.append_nil,ih arg tail pair rest]

theorem layer_transfer (t k : Nat) (D : Domain n) (good : blocks D (back H t k))
    (pw : (back H t k).Pairwise apart) :
    h H (t+k) D = dot (h H t) (submasks H t D (back H t k) D) := by
  rw [transfer,layer_row H t _ D D good pw (fun _ _ _ _ => Iff.rfl)]


theorem common_latest (t k : Nat) (pw : (back H t k).Pairwise apart)
    (A : Domain n) (a : A ∈ back H t k) (i j : Fin n) (hi : A i) (hj : A j) :
    latest H (t+k) i = latest H (t+k) j := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [back] at pw a
    obtain ⟨disjoint,pair⟩ := List.pairwise_cons.mp pw
    rw [Nat.add_succ,latest,latest]
    cases List.mem_cons.mp a with
    | inl eq =>
      subst A
      rw [if_pos hi,if_pos hj]
    | inr mem =>
      have ni : ¬H (t+k) i := fun h => disjoint A mem i h hi
      have nj : ¬H (t+k) j := fun h => disjoint A mem j h hj
      rw [if_neg ni,if_neg nj,ih pair mem]

/-- Both row formulas follow from taking a union of actual destination
    groups after a disjoint layer. No local table bounds are needed. -/
theorem grouped_layer (t k : Nat) (D : Domain n)
    (pw : (back H t k).Pairwise apart) (groups : D = whole H (t+k) D) :
    h H (t+k) D = dot (h H t) (submasks H t D (back H t k) D) ∧
    cost H w (t+k) D = cost H w t (whole H t D) + carry H w t D k := by
  have good : blocks D (back H t k) := by
    intro A a
    by_cases inc : includes D A
    · exact Or.inl inc
    right
    intro i di ai
    apply inc
    intro j aj
    have d : whole H (t+k) D i := by rw [← groups]; exact di
    exact d j (common_latest H t k pw A a j i aj ai)
  exact ⟨layer_transfer H t k D good pw,layer_cost H w t k D good⟩

/-- The incidence test uses only whether a destination receives at least
    one member of the source, independent of the exact multiplicity. -/
def touches (t u x y : Nat) := ∃ i, latest H t i = x ∧ latest H u i = y

theorem grouped_incidence (t u : Nat) (kept : Nat → Prop) (i : Fin n) :
    whole H t (fun j => kept (latest H u j)) i ↔
      ∀ y, touches H t u (latest H t i) y → kept y := by
  constructor
  · rintro w y ⟨j,a,rfl⟩
    exact w j a
  · intro p j e
    exact p _ ⟨j,e,rfl⟩


/-- The unique largest filter supported in D, represented as descending
    indices. When a gate cannot fit, no earlier use of it is allowed. -/
def trim : Nat → Domain n → List Nat
  | 0, _ => []
  | t+1, D => if includes D (H t) then t :: trim t D else trim t (avoid D (H t))

def eval : List Nat → Domain n → Nat
  | [], _ => 1
  | i :: L, D => eval L (avoid D (H i)) + if includes D (H i) then eval L D else 0

def meet (D E : Domain n) : Domain n := fun i => D i ∧ E i

theorem trim_eval (t : Nat) (D E : Domain n) :
    eval H (trim H t D) E = h H t (meet D E) := by
  induction t generalizing D E with
  | zero => rfl
  | succ t ih =>
    have test : includes (meet D E) (H t) ↔ includes D (H t) ∧ includes E (H t) :=
      ⟨fun e => ⟨fun i hi => (e i hi).1,fun i hi => (e i hi).2⟩,
       fun e i hi => ⟨e.1 i hi,e.2 i hi⟩⟩
    rw [trim,h,test]
    by_cases inc : includes D (H t)
    · have om : meet D (avoid E (H t)) = avoid (meet D E) (H t) := by
        funext i
        exact propext ⟨fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩,fun a => ⟨a.1.1,a.1.2,a.2⟩⟩
      rw [if_pos inc,eval,ih,ih D E,om]
      simp [inc]
    · have om : meet (avoid D (H t)) E = avoid (meet D E) (H t) := by
        funext i
        exact propext ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩
      rw [if_neg inc, ih,om]
      simp [inc]

theorem trim_full (t : Nat) (D : Domain n) :
    eval H (trim H t D) full = h H t D := by
  rw [trim_eval]
  have req : meet D full = D := by
    funext i
    exact propext ⟨fun e => e.1,fun e => ⟨e,trivial⟩⟩
  rw [req]

theorem trimmed_dominates (t : Nat) (D : Domain n) (S : Nat → Prop)
    (fits : Fits H S t D) (i : Nat) (lt : i < t) (sel : S i) : i ∈ trim H t D := by
  induction t generalizing D with
  | zero => omega
  | succ t ih =>
    rw [trim]
    split
    · by_cases eq : i = t
      · exact List.mem_cons.mpr (Or.inl eq)
      exact List.mem_cons_of_mem _ (ih D (restriction fits) (by omega))
    · rename_i miss
      have no : ¬S t := fun yes => miss (fun i h => (fits t (by omega) yes i h).1)
      have ne : i ≠ t := fun eq => no (eq ▸ sel)
      exact ih _ (omission fits no) (by omega)

theorem trimmed_ok (t : Nat) (D : Domain n) :
    (∀ i ∈ trim H t D, i < t) ∧ Fits H (fun i => i ∈ trim H t D) t D := by
  induction t generalizing D with
  | zero => exact ⟨fun _ a => by contradiction, fun _ h => by omega⟩
  | succ t ih =>
    rw [trim]
    split
    · rename_i inc
      obtain ⟨bound,ok⟩ := ih D
      constructor
      · intro i a
        cases List.mem_cons.mp a with
        | inl e => omega
        | inr h => exact Nat.lt_succ_of_lt (bound i h)
      intro i lt sel m hm
      cases List.mem_cons.mp sel with
      | inl e =>
        subst i
        exact ⟨inc m hm,fun j l u => by omega⟩
      | inr h =>
        obtain ⟨d,r⟩ := ok i (bound i h) h m hm
        refine ⟨d,?_⟩
        intro j l u e
        by_cases jt : j = t
        · exact List.mem_cons.mpr (Or.inl jt)
        exact List.mem_cons_of_mem _ (r j l (by omega) e)
    · obtain ⟨bound,ok⟩ := ih (avoid D (H t))
      refine ⟨fun i a => Nat.lt_succ_of_lt (bound i a),?_⟩
      intro i lt sel m hm
      obtain ⟨⟨d,no⟩,r⟩ := ok i (bound i sel) sel m hm
      refine ⟨d,?_⟩
      intro j l u e
      by_cases jt : j = t
      · subst j
        exact False.elim (no e)
      exact r j l (by omega) e

theorem trimmed_charge (t : Nat) (D : Domain n) :
    charge w (fun i => i ∈ trim H t D) t = cost H w t D := by
  apply Nat.le_antisymm (charge_le H w t D _ (trimmed_ok H t D).2)
  obtain ⟨S,ok,e⟩ := charge_attained H w t D
  rw [← e]
  have sub := trimmed_dominates H t D S ok
  suffices ∀ k, k ≤ t → charge w S k ≤ charge w (fun i => i ∈ trim H t D) k from
    this t (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro; exact Nat.le_refl 0
  | succ k ih =>
    intro le
    have p := ih (by omega)
    rw [charge,charge]
    by_cases yes : S k
    · rw [if_pos yes,if_pos (sub k (by omega) yes)]
      omega
    · rw [if_neg yes]
      split <;> omega

/-- Adjacent disjoint events commute numerically on every input vector. -/
def applyGate (v : Domain n → Nat) (A D : Domain n) :=
  v (avoid D A) + if includes D A then v D else 0

theorem disjoint_commute (v : Domain n → Nat) (A B : Domain n) (ab : apart A B) :
    applyGate (applyGate v A) B = applyGate (applyGate v B) A := by
  funext D
  have eq : avoid (avoid D A) B = avoid (avoid D B) A := by
    funext i
    exact propext ⟨fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩,fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩⟩
  have ea : includes (avoid D B) A ↔ includes D A :=
    ⟨fun h i a => (h i a).1,fun h i a => ⟨h i a,ab i a⟩⟩
  have eb : includes (avoid D A) B ↔ includes D B :=
    ⟨fun h i b => (h i b).1,fun h i b => ⟨h i b,fun a => ab i a b⟩⟩
  unfold applyGate
  rw [eq,ea,eb]
  by_cases a : includes D A <;> by_cases b : includes D B <;> simp [a,b] <;> omega

theorem swap_adjacent (i j : Nat) (L : List Nat) (ab : apart (H i) (H j)) :
    eval H (i :: j :: L) = eval H (j :: i :: L) :=
  disjoint_commute (eval H L) (H j) (H i) (fun m hj hi => ab m hi hj)


/-- A derivation records only adjacent interchanges of disjoint gates.
    As everywhere above, lists are in reverse execution order. -/
inductive Reorder : List Nat → List Nat → Prop where
  | same (L) : Reorder L L
  | under {L R} (i : Nat) : Reorder L R → Reorder (i :: L) (i :: R)
  | swap {i j L} : apart (H i) (H j) → Reorder (i :: j :: L) (j :: i :: L)
  | trans {L M R} : Reorder L M → Reorder M R → Reorder L R

theorem reorder_eval {L R : List Nat} (p : Reorder H L R) : eval H L = eval H R := by
  induction p with
  | same => rfl
  | under i _ ih =>
    funext D
    rw [eval,eval,ih]
  | swap ab => exact swap_adjacent H _ _ _ ab
  | trans _ _ a b => exact a.trans b

theorem bubble (i : Nat) (L R : List Nat) (all : ∀ j ∈ L, apart (H i) (H j)) :
    Reorder H (i :: (L ++ R)) (L ++ (i :: R)) := by
  induction L with
  | nil => exact .same _
  | cons j L ih =>
    exact .trans (.swap (all j (by simp)))
      (.under j (ih (fun k e => all k (List.mem_cons_of_mem _ e))))

def prefixRev : Nat → List Nat
  | 0 => []
  | t+1 => t :: prefixRev t

theorem trim_last (t : Nat) (D : Domain n) :
    ∃ rest, Reorder H (prefixRev t) (trim H t D ++ rest) := by
  induction t generalizing D with
  | zero => exact ⟨[],.same []⟩
  | succ t ih =>
    rw [prefixRev,trim]
    split
    · obtain ⟨rest,p⟩ := ih D
      exact ⟨rest,.under t p⟩
    · obtain ⟨rest,p⟩ := ih (avoid D (H t))
      obtain ⟨bound,ok⟩ := trimmed_ok H t (avoid D (H t))
      refine ⟨t :: rest,.trans (.under t p) (bubble H t _ _ ?_)⟩
      intro j sel i hit old
      exact (ok j (bound j sel) sel i old).1.2 hit

/-- Any supported filter can run last. This proof uses no bounds,
    numerical table or ordering convention on the participants. -/
theorem filter_last (t : Nat) (D : Domain n) (S : Nat → Prop) (ok : Fits H S t D) :
    ∃ suffixList rest, Reorder H (prefixRev t) (suffixList ++ rest) ∧
      ∀ i, i ∈ suffixList ↔ i < t ∧ S i := by
  induction t generalizing D with
  | zero => exact ⟨[],[],.same [],by simp⟩
  | succ t ih =>
    rw [prefixRev]
    by_cases yes : S t
    · obtain ⟨L,R,p,mem⟩ := ih D (restriction ok)
      refine ⟨t :: L,R,.under t p,?_⟩
      intro i
      rw [List.mem_cons,mem]
      by_cases eq : i = t
      · subst i
        simp [yes]
      · simp only [eq,false_or, Nat.lt_succ_iff]
        exact and_congr_left (fun _ => ⟨Nat.le_of_lt,fun le => Nat.lt_of_le_of_ne le eq⟩)
    · obtain ⟨L,R,p,mem⟩ := ih _ (omission ok yes)
      have dis (j) (sel : j ∈ L) : apart (H t) (H j) := by
        intro i hit old
        obtain ⟨lt,s⟩ := (mem j).mp sel
        exact yes ((ok j (by omega) s i old).2 t lt (by omega) hit)
      refine ⟨L,t :: R,.trans (.under t p) (bubble H t L R dis),?_⟩
      intro i
      rw [mem]
      constructor
      · exact fun e => ⟨by omega,e.2⟩
      · intro e
        have ne : i ≠ t := fun eq => yes (eq ▸ e.2)
        exact ⟨by omega,e.2⟩

#print axioms reorder_eval
#print axioms trim_last
#print axioms filter_last
#print axioms disjoint_commute
#print axioms swap_adjacent
#print axioms rounded
#print axioms transfer
#print axioms full_row
#print axioms live_row
#print axioms charge_le
#print axioms charge_attained
#print axioms cost_rounded
#print axioms layer_cost
#print axioms layer_row
#print axioms layer_transfer
#print axioms common_latest
#print axioms grouped_layer
#print axioms grouped_incidence
#print axioms trim_eval
#print axioms trim_full
#print axioms trimmed_dominates
#print axioms trimmed_ok
#print axioms trimmed_charge
end
end MarriageChain.Grouped
