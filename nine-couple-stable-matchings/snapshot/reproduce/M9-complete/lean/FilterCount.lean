import Case79
/- A direct code for upper sets by the supported-filter recurrence.
   OpenAI Codex, under the author’s direction. -/
namespace MarriageChain
open Classical
noncomputable section
variable {n : Nat} {P : Profile n}
abbrev Domain (n : Nat) := Fin n → Prop

def avoid (A B : Domain n) : Domain n := fun i => A i ∧ ¬ B i
def includes (A B : Domain n) := ∀ i, B i → A i

variable (H : Nat → Domain n)
def h : Nat → Domain n → Nat
  | 0, _ => 1
  | t+1, D => h t (avoid D (H t)) + (if includes D (H t) then h t D else 0)

def index (S : Nat → Prop) : Nat → Domain n → Nat
  | 0, _ => 0
  | t+1, D => if S t then h H t (avoid D (H t)) + index S t D
               else index S t (avoid D (H t))

def Fits (S : Nat → Prop) (t : Nat) (D : Domain n) :=
  ∀ k, k < t → S k → ∀ i, H k i → D i ∧ ∀ j, k < j → j < t → H j i → S j

variable {H} {S T : Nat → Prop} {t : Nat} {D : Domain n}
theorem restriction (a : Fits H S (t+1) D) : Fits H S t D := by
  intro k b l i y
  obtain ⟨inD,later⟩ := a k (by omega) l i y
  exact ⟨inD,fun j klt jlt => later j klt (by omega)⟩

theorem omission (a : Fits H S (t+1) D) (ns : ¬ S t) :
    Fits H S t (avoid D (H t)) := by
  intro k b l i y
  obtain ⟨inD,later⟩ := a k (by omega) l i y
  exact ⟨⟨inD,fun p => ns (later t b (by omega) p)⟩,
    fun j klt jlt => later j klt (by omega)⟩

theorem index_bound (a : Fits H S t D) : index H S t D < h H t D := by
  induction t generalizing D with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    rw [index,h]
    by_cases last : S t
    · have ok : includes D (H t) := fun i y => (a t (by omega) last i y).1
      rw [if_pos last,if_pos ok]
      exact Nat.add_lt_add_left (ih (restriction a)) _
    · rw [if_neg last]
      exact Nat.lt_of_lt_of_le (ih (omission a last)) (Nat.le_add_right _ _)

theorem index_inj (a : Fits H S t D) (b : Fits H T t D)
    (e : index H S t D = index H T t D) : ∀ k, k < t → (S k ↔ T k) := by
  induction t generalizing D with
  | zero => intro k bound; omega
  | succ t ih =>
    rw [index,index] at e
    by_cases l : S t <;> by_cases r : T t
    · rw [if_pos l,if_pos r] at e
      have prev := ih (restriction a) (restriction b) (Nat.add_left_cancel e)
      intro k bound
      by_cases q : k = t
      · subst k
        exact iff_of_true l r
      · exact prev k (by omega)
    · rw [if_pos l,if_neg r] at e
      have p := index_bound (omission b r)
      omega
    · rw [if_neg l,if_pos r] at e
      have p := index_bound (omission a l)
      omega
    · rw [if_neg l,if_neg r] at e
      have prev := ih (omission a l) (omission b r) e
      intro k bound
      by_cases q : k = t
      · subst k
        exact iff_of_false l r
      · exact prev k (by omega)

variable (C : Chain P)
def complementAt (A : Fin C.len → Prop) (t : Nat) := ∃ b : t < C.len, ¬ A ⟨t,b⟩

theorem complement_fits {A : Fin C.len → Prop} (good : Ideal (levels C) A) :
    Fits (Changed C) (complementAt C A) C.len (fun _ => True) := by
  intro k _ source i hk
  obtain ⟨bound,no⟩ := source
  refine ⟨trivial,?_⟩
  intro j better hj hit
  exact ⟨hj,fun yes => no (good ⟨k,bound⟩ ⟨j,hj⟩ (.shared _ _ i better hk hit) yes)⟩

def fullCount := h (Changed C) C.len (fun _ => True)

theorem encode :
    ∃ code : {A : Fin C.len → Prop // Ideal (levels C) A} → Fin (fullCount C),
        ∀ u v, code u = code v → u = v := by
  let code := fun u : {A : Fin C.len → Prop // Ideal (levels C) A} =>
    (⟨_,index_bound (complement_fits C u.property)⟩ : Fin (fullCount C))
  refine ⟨code,?_⟩
  intro u v e
  have same := index_inj (complement_fits C u.property) (complement_fits C v.property)
    (congrArg Fin.val e)
  apply Subtype.ext
  funext k
  apply propext
  have h := same k.val k.isLt
  constructor
  · intro a
    apply Classical.byContradiction
    intro l
    obtain ⟨_,no⟩ := h.mpr ⟨k.isLt,l⟩
    exact no a
  · intro a
    apply Classical.byContradiction
    intro l
    obtain ⟨_,no⟩ := h.mp ⟨k.isLt,l⟩
    exact no a

theorem family_le {a : Nat} (family : Fin a → Matching n) (good : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j) : a ≤ fullCount C := by
  obtain ⟨code,unique⟩ := encode C
  exact count_le (lattice P) (levels C) family good distinct code unique

theorem reduction79 {P : Profile 9} (pairs : Enumerates (HasPair P) 79)
    {a : Nat} (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j) :
    ∃ C : Chain P, Enumerates (Participation C) 70 ∧
     (∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1))) ∧
     (∀ i k j, Entry C i k → j < k → C.atIndex j i ≠ C.atIndex k i) ∧
     a ≤ fullCount C := by
  obtain ⟨C,cost,cycles,noreturn⟩ := represents pairs
  exact ⟨C,cost,cycles,noreturn,family_le C family good distinct⟩

open MarriageUpper

theorem upper79_of_search {P : Profile 9} (pairs : Enumerates (HasPair P) 79)
    {X I : Type} (S : System X I) (D : System.Table X I)
    (valid : S.Valid) (checked : S.Checked D 421 70)
    (computation : ∀ C : Chain P, Enumerates (Participation C) 70 →
      (∀ k, k < C.len → SingleCycle (C.atIndex k) (C.atIndex (k+1))) →
      (∀ i k j, Entry C i k → j < k → C.atIndex j i ≠ C.atIndex k i) →
      ∃ x z, D.cost z = 70 ∧ Path S.edge x z ∧ S.covered D x ∧
        fullCount C ≤ S.score z ∧ (∀ w, ¬ S.Admits D 421 70 x z w))
    {a : Nat} (family : Fin a → Matching 9) (good : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j) : a ≤ 420 := by
  obtain ⟨C,cost,cycles,noreturn,le⟩ := reduction79 pairs family good distinct
  obtain ⟨x,z,ending,path,root,score,none⟩ := computation C cost cycles noreturn
  apply Nat.le_trans (Nat.le_trans le score)
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨_,_,survives⟩ := S.necessary D valid checked path ending hit
  obtain ⟨w,passed,_⟩ := survives root
  exact none w passed

#print axioms reduction79
#print axioms upper79_of_search
end
end MarriageChain
