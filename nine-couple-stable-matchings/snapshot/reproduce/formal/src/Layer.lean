import Realize
/-!
# Exact transfer of supported-filter counts on layers of a nine-person walk

Prepared using OpenAI Codex under the author’s direction.

Groups are pulled back to men by the index of their latest event (one-based,
with zero for untouched men). Empty group labels are harmless. Lists encode
rows with repetitions in the sense of MarriageUpper.dot. The old coordinates
are queried using only source-to-destination incidence. None of the proofs
assumes a tabulated numerical result or that a program enumerated the layers.
-/

namespace MarriageChain.Nine.Layer
open Classical MarriageUpper
noncomputable section

abbrev Events := Nat → Domain 9
abbrev Groups := Fin 9 → Nat
abbrev Mask := Nat → Prop

def last (H : Events) : Nat → Groups
  | 0 => fun _ => 0
  | t+1 => fun i => if H t i then t+1 else last H t i

def universeMask : Mask := fun _ => True
def read (A : Groups) (X : Mask) : Domain 9 := fun i => X (A i)
def round (A : Groups) (D : Domain 9) : Domain 9 :=
  fun i => ∀ j, A j = A i → D j
def link (A B : Groups) (a b : Nat) := ∃ i, A i = a ∧ B i = b
def project (R : Nat → Nat → Prop) (X : Mask) : Mask :=
  fun a => ∀ b, R a b → X b

variable {H : Events} {t k l : Nat} {i : Fin 9} {D E : Domain 9}
  {S T : Nat → Prop}

theorem last_eq :
    last H t i = k+1 ↔ k < t ∧ H k i ∧ ∀ j, k < j → j < t → ¬ H j i := by
  induction t with
  | zero => simp [last]
  | succ t ih =>
    simp only [last]
    by_cases hit : H t i
    · rw [if_pos hit]
      constructor
      · intro eq
        have e : t = k := by omega
        subst k
        exact ⟨by omega,hit,fun j hj jt => by omega⟩
      · rintro ⟨hk,_,after⟩
        by_cases less : k < t
        · exact False.elim (after t less (by omega) hit)
        omega
    · rw [if_neg hit,ih]
      constructor
      · rintro ⟨hk,hi,after⟩
        refine ⟨by omega,hi,?_⟩
        intro j kj jt
        by_cases eq : j = t
        · exact eq.symm ▸ hit
        exact after j kj (by omega)
      · rintro ⟨hk,hi,after⟩
        have ne : k ≠ t := by rintro rfl; contradiction
        exact ⟨by omega,hi,fun j kj jt => after j kj (by omega)⟩

theorem last_ge (hk : k < t) (hit : H k i) : k < last H t i := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [last]
    split
    · omega
    · have ne : k ≠ t := by rintro rfl; contradiction
      exact ih (by omega)

/-- A filter using a man contains his last event and therefore uses every
    other man with that same last event. -/
theorem fits_round (fit : Fits H S t D) : Fits H S t (round (last H t) D) := by
  intro k hk sk i hit
  refine ⟨?_, (fit k hk sk i hit).2⟩
  intro j eq
  have ge := last_ge hk hit
  cases p : last H t i with
  | zero => omega
  | succ r =>
    have hi := last_eq.mp p
    have hj := last_eq.mp (eq.trans p)
    have sr : S r := by
      by_cases e : k = r
      · exact e ▸ sk
      exact (fit k hk sk i hit).2 r (by omega) hi.1 hi.2.1
    exact (fit r hi.1 sr j hj.2.1).1

theorem fits_mono (fit : Fits H S t D) (inc : includes E D) : Fits H S t E :=
  fun k hk sk i hit => ⟨inc i (fit k hk sk i hit).1, (fit k hk sk i hit).2⟩

theorem index_eq (same : ∀ k, k < t → (S k ↔ T k)) (H : Events) (D : Domain 9) :
    index H S t D = index H T t D := by
  induction t generalizing D with
  | zero => rfl
  | succ t ih =>
    have recEq := ih (fun k hk => same k (by omega))
    rw [index,index,propext (same t (by omega)),recEq,recEq (avoid D (H t))]

theorem h_transfer (same : ∀ S, Fits H S t D → Fits H S t E) :
    h H t D ≤ h H t E := by
  have witness (r : Fin (h H t D)) : ∃ S, Fits H S t D ∧ index H S t D = r.val := by
    obtain ⟨S,fit,num,_⟩ := index_onto r.isLt (fun _ => False)
    exact ⟨S,fit,num⟩
  let F r := choose (witness r)
  have fit (r) : Fits H (F r) t E := same _ (choose_spec (witness r)).1
  have num (r) : index H (F r) t D = r.val := (choose_spec (witness r)).2
  let f (r) := (⟨_,index_bound (fit r)⟩ : Fin (h H t E))
  apply fin_size_bound f
  intro a b eq
  have on := index_inj (fit a) (fit b) (congrArg Fin.val eq)
  exact Fin.ext ((num a).symm.trans ((index_eq on H D).trans (num b)))

theorem h_round (H : Events) (t : Nat) (D : Domain 9) :
    h H t D = h H t (round (last H t) D) :=
  Nat.le_antisymm (h_transfer (fun _ => fits_round))
    (h_transfer (fun _ fit => fits_mono fit (fun i hi => hi i rfl)))

theorem read_project (A B : Groups) (X : Mask) :
    read A (project (link A B) X) = round A (read B X) := by
  funext i
  apply propext
  constructor
  · exact fun p j hj => p (B j) ⟨j,hj,rfl⟩
  · rintro p b ⟨j,hj,rfl⟩
    exact p j hj

def values (H : Events) (t : Nat) (X : Mask) := h H t (read (last H t) X)

theorem h_project (H : Events) (t : Nat) (B : Groups) (X : Mask) :
    h H t (read B X) = values H t (project (link (last H t) B) X) := by
  rw [values,read_project]
  exact h_round _ _ _

#print axioms h_round
#print axioms h_project

def Separate (H : Events) (t l : Nat) :=
  ∀ k, t ≤ k → ∀ j, k < j → j < t+l → ∀ i, H k i → ¬ H j i

def Two (H : Events) (t l : Nat) :=
  ∀ k, t ≤ k → k < t+l → ∃ i j, i ≠ j ∧ H k i ∧ H k j

def Blocks (H : Events) (t l : Nat) (B : Groups) :=
  ∀ k, t ≤ k → k < t+l → ∀ i, H k i ↔ B i = k+1

theorem blocks (sep : Separate H t l) : Blocks H t l (last H (t+l)) := by
  intro k lo hi i
  rw [last_eq]
  exact ⟨fun m => ⟨hi,m,fun j kj jl => sep k lo j kj jl i m⟩, fun h => h.2.1⟩

theorem walk_two {W : Walk} {c : Nat} (legal : Legal W c) (endAt : t+l ≤ W.len) :
    Two (moves W) t l := by
  intro k _ hk
  obtain ⟨m,hm,_,f,one,_,diff⟩ := legal.cycles k (by omega)
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  refine ⟨f a,f b,?_,(diff _).mpr ⟨a,rfl⟩,(diff _).mpr ⟨b,rfl⟩⟩
  intro e
  have d : (0 : Nat) = 1 := congrArg Fin.val (one _ _ e)
  omega

def erase (X : Mask) (b : Nat) : Mask := fun j => X j ∧ j ≠ b

/-- Expand the blocks in decreasing index, omission first. A block not
    queried is forced absent. Equal projected coordinates are retained. -/
def row (R : Nat → Nat → Prop) (t : Nat) : Nat → Mask → List Mask
  | 0, X => [project R X]
  | l+1, X => row R t l (erase X (t+l+1)) ++
      (if X (t+l+1) then row R t l X else [])

theorem transfer_aux {B : Groups} (exactB : Blocks H t l B) (two : Two H t l) (X : Mask) :
    h H (t+l) (read B X) = dot (values H t) (row (link (last H t) B) t l X) := by
  induction l generalizing X with
  | zero =>
    rw [Nat.add_zero,row,dot,dot,Nat.add_zero]
    exact h_project _ _ _ _
  | succ l ih =>
    have step := ih
      (fun k a b => exactB k a (by omega))
      (fun k a b => two k a (by omega))
    have gate := exactB (t+l) (by omega) (by omega)
    have gone : avoid (read B X) (H (t+l)) = read B (erase X (t+l+1)) := by
      funext i
      simp only [read,avoid,erase,gate i,ne_eq]
    have hit : includes (read B X) (H (t+l)) ↔ X (t+l+1) := by
      obtain ⟨i,_,_,hi,_⟩ := two (t+l) (by omega) (by omega)
      constructor
      · intro all
        exact (gate i).mp hi ▸ (show X (B i) from all i hi)
      · intro x j hj
        change X (B j)
        rw [(gate j).mp hj]
        exact x
    rw [Nat.add_succ,h,gone,row,dot_append,step,propext hit]
    by_cases yes : X (t+l+1)
    · rw [if_pos yes,if_pos yes,step]
    · rw [if_neg yes,if_neg yes,dot]

def incidenceRow (H : Events) (t l : Nat) :=
  row (link (last H t) (last H (t+l))) t l

theorem transfer (sep : Separate H t l) (two : Two H t l) (X : Mask) :
    values H (t+l) X = dot (values H t) (incidenceRow H t l X) :=
  transfer_aux (blocks sep) two X

theorem walk_transfer {W : Walk} {c : Nat} (legal : Legal W c) (endAt : t+l ≤ W.len)
    (sep : Separate (moves W) t l) (X : Mask) :
    values (moves W) (t+l) X =
      dot (values (moves W) t) (incidenceRow (moves W) t l X) :=
  transfer sep (walk_two legal endAt) X

#print axioms walk_transfer

/-- The other terms of the full row. -/
def extra (R : Nat → Nat → Prop) (t : Nat) : Nat → List Mask
  | 0 => []
  | l+1 => row R t l (erase universeMask (t+l+1)) ++ extra R t l

theorem full_row (R : Nat → Nat → Prop) (t l : Nat) :
    row R t l universeMask = extra R t l ++ [universeMask] := by
  induction l with
  | zero =>
    have eq : project R universeMask = universeMask := by
      funext a
      exact propext ⟨fun _ => trivial,fun _ _ _ => trivial⟩
    rw [row,eq,extra,List.nil_append]
  | succ l ih =>
    rw [row,if_pos (show universeMask (t+l+1) from trivial),ih,extra,List.append_assoc]

theorem row_sub (A B : Groups) (t l : Nat) (X Y : Mask)
    (mem : Y ∈ row (link A B) t l X) : includes (read B X) (read A Y) := by
  induction l generalizing X with
  | zero =>
    rw [row,List.mem_singleton] at mem
    subst Y
    rw [read_project]
    exact fun i p => p i rfl
  | succ l ih =>
    rw [row,List.mem_append] at mem
    rcases mem with omitB | incB
    · exact fun i p => (ih _ omitB i p).1
    · split at incB
      · exact ih _ incB
      · contradiction

/-- Physical interpretation of size at most seven. -/
def Narrow (D : Domain 9) := ∃ i j, i ≠ j ∧ ¬ D i ∧ ¬ D j

theorem narrow_sub (small : Narrow D) (inc : includes D E) : Narrow E := by
  obtain ⟨i,j,ne,a,b⟩ := small
  exact ⟨i,j,ne,fun p => a (inc i p),fun p => b (inc j p)⟩

theorem extra_narrow (A B : Groups) (exactB : Blocks H t l B)
    (two : Two H t l) (Y : Mask)
    (mem : Y ∈ extra (link A B) t l) : Narrow (read A Y) := by
  induction l with
  | zero => rw [extra] at mem; contradiction
  | succ l ih =>
    rw [extra,List.mem_append] at mem
    rcases mem with missed | prior
    · apply narrow_sub _ (row_sub _ _ _ _ _ _ missed)
      obtain ⟨i,j,ne,hi,hj⟩ := two (t+l) (by omega) (by omega)
      have gate := exactB (t+l) (by omega) (by omega)
      exact ⟨i,j,ne,fun p => p.2 ((gate i).mp hi),fun p => p.2 ((gate j).mp hj)⟩
    · exact ih (fun k a b => exactB k a (by omega))
        (fun k a b => two k a (by omega)) prior

/-- Each stored row queries only stored inputs. The full row has precisely
    one full term, last, with every remaining term missing two men. -/
theorem row_support (sep : Separate H t l) (two : Two H t l) (X : Mask)
    (store : X = universeMask ∨ Narrow (read (last H (t+l)) X))
    (Y : Mask) (mem : Y ∈ incidenceRow H t l X) :
    (X = universeMask ∧ Y = universeMask) ∨ Narrow (read (last H t) Y) := by
  rcases store with full | small
  · subst X
    rw [incidenceRow,full_row,List.mem_append,List.mem_singleton] at mem
    exact mem.elim (fun m => .inr (extra_narrow _ _ (blocks sep) two Y m))
      (fun y => .inl ⟨rfl,y⟩)
  · exact .inr (narrow_sub small (row_sub _ _ _ _ _ _ mem))

#print axioms row_support

/-- A single event as a transfer operator. -/
def step (v : Domain 9 → Nat) (A : Domain 9) : Domain 9 → Nat :=
  fun D => v (avoid D A) + (if includes D A then v D else 0)

theorem h_step (H : Events) (t : Nat) : h H (t+1) = step (h H t) (H t) := by
  funext D
  rw [h]
  rfl

theorem step_comm (v : Domain 9 → Nat) (A B : Domain 9) (disj : ∀ i, A i → ¬ B i) :
    step (step v A) B = step (step v B) A := by
  funext D
  have swap : avoid (avoid D B) A = avoid (avoid D A) B :=
    funext fun i => propext ⟨fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩,fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩⟩
  have ia : includes (avoid D B) A ↔ includes D A :=
    ⟨fun p i hi => (p i hi).1,fun p i hi => ⟨p i hi,disj i hi⟩⟩
  have ib : includes (avoid D A) B ↔ includes D B :=
    ⟨fun p i hi => (p i hi).1,fun p i hi => ⟨p i hi,fun h => disj i h hi⟩⟩
  simp only [step,swap,ia,ib]
  by_cases a : includes D A <;> by_cases b : includes D B <;> simp only [a,b,if_true,if_false] <;> omega

#print axioms step_comm

/-- The physical-prefix system for this walk. U and G are external numerical
    upper and gain tables, pulled back to prefixes. Its edges are all nonempty
    disjoint segments. No particular set of computed graph edges is assumed. -/
def system (W : Walk) (U : Nat → Mask → Nat) (G : Nat → Nat) :
    System Nat Mask where
  edge t u := t < u ∧ u ≤ W.len ∧ Separate (moves W) t (u-t)
  h := values (moves W)
  U := U
  G := G
  A t u := incidenceRow (moves W) t (u-t)
  full := universeMask
  extra t u := extra (link (last (moves W) t) (last (moves W) (t+(u-t)))) t (u-t)

theorem system_valid {W : Walk} {c : Nat} (legal : Legal W c)
    (U : Nat → Mask → Nat) (G : Nat → Nat)
    (ceil : ∀ t X, values (moves W) t X ≤ U t X) : (system W U G).Valid := by
  refine ⟨ceil,?_,fun t u _ => full_row _ _ _⟩
  intro t u e X
  obtain ⟨lt,bound,sep⟩ := e
  have eq : t+(u-t) = u := by omega
  have step := walk_transfer legal (by omega : t+(u-t) ≤ W.len) sep X
  exact (congrArg (fun v => values (moves W) v X) eq.symm).trans step

theorem system_score (W : Walk) (U : Nat → Mask → Nat) (G : Nat → Nat) :
    (system W U G).score W.len = score W := rfl

#print axioms system_valid


/-! ## Largest supported filters and their cost transfer -/

/-- Union of all supported filters in the prefix, truncated at its end. -/
def largest (H : Events) (t : Nat) (D : Domain 9) (k : Nat) :=
  k < t ∧ ∃ S, Fits H S t D ∧ S k

theorem largest_fits (H : Events) (t : Nat) (D : Domain 9) :
    Fits H (largest H t D) t D := by
  rintro k hk ⟨_,S,fit,hit⟩ i hi
  obtain ⟨ok,fut⟩ := fit k hk hit i hi
  exact ⟨ok,fun j kj jt hj => ⟨jt,S,fit,fut j kj jt hj⟩⟩

theorem largest_round (H : Events) (t : Nat) (D : Domain 9) :
    largest H t D = largest H t (round (last H t) D) := by
  funext k
  apply propext
  constructor
  · rintro ⟨hk,S,fit,hit⟩
    exact ⟨hk,S,fits_round fit,hit⟩
  · rintro ⟨hk,S,fit,hit⟩
    exact ⟨hk,S,fits_mono fit (fun i p => p i rfl),hit⟩

theorem largest_pre (hk : k < t) (aligned : ∀ i, H t i → ∀ j, H t j → D i → D j) :
    largest H (t+1) D k ↔ largest H t D k := by
  constructor
  · rintro ⟨_,S,fit,hit⟩
    exact ⟨hk,S,restriction fit,hit⟩
  · rintro ⟨_,S,fit,hit⟩
    let T := fun j => (j < t ∧ S j) ∨ (j = t ∧ includes D (H t))
    refine ⟨by omega,T,?_,.inl ⟨hk,hit⟩⟩
    intro r _ sel i hi
    rcases sel with ⟨rt,sr⟩ | ⟨rfl,inc⟩
    · obtain ⟨ok,fut⟩ := fit r rt sr i hi
      refine ⟨ok,?_⟩
      intro j rj jt hj
      by_cases eq : j = t
      · subst j
        exact .inr ⟨rfl,fun a ha => aligned i hj a ha ok⟩
      · exact .inl ⟨by omega,fut j rj (by omega) hj⟩
    · exact ⟨inc i hi,fun j rj jt => by omega⟩

theorem largest_top (H : Events) (t : Nat) (D : Domain 9) :
    largest H (t+1) D t ↔ includes D (H t) := by
  constructor
  · rintro ⟨_,S,fit,hit⟩ i hi
    exact (fit t (by omega) hit i hi).1
  · intro inc
    refine ⟨by omega,fun j => j = t,?_,rfl⟩
    intro j _ eq i hi
    subst j
    exact ⟨inc i hi,fun j tj jt => by omega⟩

/-- Sum over an indexed prefix. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumN f t + f t

theorem sumN_congr {f g : Nat → Nat} (eq : ∀ j, j < t → f j = g j) :
    sumN f t = sumN g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sumN,sumN,eq t (by omega),ih (fun j hj => eq j (by omega))]

def cost (H : Events) (w : Nat → Nat) (t : Nat) (D : Domain 9) :=
  sumN (fun k => if largest H t D k then w k else 0) t

theorem cost_step (w : Nat → Nat)
    (aligned : ∀ i, H t i → ∀ j, H t j → D i → D j) :
    cost H w (t+1) D = cost H w t D + if includes D (H t) then w t else 0 := by
  unfold cost
  rw [sumN]
  simp only [largest_top]
  congr 1
  apply sumN_congr
  intro k hk
  simp only [largest_pre hk aligned]

/-- Contribution of the marked groups of the new layer selected by X. -/
def carry (w : Nat → Nat) (t : Nat) (X : Mask) : Nat → Nat
  | 0 => 0
  | l+1 => carry w t X l + if X (t+l+1) then w (t+l) else 0

theorem cost_transfer_aux {B : Groups} (exactB : Blocks H t l B) (two : Two H t l)
    (w : Nat → Nat) (X : Mask) :
    cost H w (t+l) (read B X) = cost H w t (read B X) + carry w t X l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have recEq := ih (fun k a b => exactB k a (by omega))
      (fun k a b => two k a (by omega))
    have gate := exactB (t+l) (by omega) (by omega)
    have hit : includes (read B X) (H (t+l)) ↔ X (t+l+1) := by
      obtain ⟨i,_,_,hi,_⟩ := two (t+l) (by omega) (by omega)
      constructor
      · intro all
        exact (gate i).mp hi ▸ (show X (B i) from all i hi)
      · intro x j hj
        change X (B j)
        rw [(gate j).mp hj]
        exact x
    have aligned : ∀ i, H (t+l) i → ∀ j, H (t+l) j → read B X i → read B X j := by
      intro i hi j hj
      simp only [read,(gate i).mp hi,(gate j).mp hj,imp_self]
    rw [Nat.add_succ,cost_step w aligned,recEq,propext hit,carry,Nat.add_assoc]

def C (H : Events) (w : Nat → Nat) (t : Nat) (X : Mask) :=
  cost H w t (read (last H t) X)

/-- In particular w may be the number of men in each event. -/
theorem cost_transfer (sep : Separate H t l) (two : Two H t l)
    (w : Nat → Nat) (X : Mask) :
    C H w (t+l) X =
      C H w t (project (link (last H t) (last H (t+l))) X) + carry w t X l := by
  unfold C
  rw [cost_transfer_aux (blocks sep) two w X,read_project]
  unfold cost
  rw [← largest_round]

#print axioms largest_fits
#print axioms cost_transfer

/-! ## Arbitrarily labelled old and new groups; unordered marked columns -/

/-- Masks for the old vertex can be indexed by any labels. A label class
    may refine but may not merge two distinct latest-event classes. -/
def Refines (H : Events) (t : Nat) (A : Groups) :=
  ∀ i j, A i = A j → last H t i = last H t j

/-- The marked label for each event denotes exactly the men in that event. -/
def Labels (H : Events) (t l : Nat) (B : Groups) (g : Nat → Nat) :=
  ∀ k, t ≤ k → k < t+l → ∀ i, H k i ↔ B i = g k

theorem h_labels {A : Groups} (part : Refines H t A) (B : Groups) (X : Mask) :
    h H t (read B X) = h H t (read A (project (link A B) X)) := by
  rw [read_project]
  refine Nat.le_antisymm (h_transfer ?_) (h_transfer ?_)
  · intro S fit
    exact fits_mono (fits_round fit) (fun i p j eq => p j (part j i eq))
  · exact fun S fit => fits_mono fit (fun i hi => hi i rfl)

theorem largest_labels {A : Groups} (part : Refines H t A) (B : Groups) (X : Mask) :
    largest H t (read B X) = largest H t (read A (project (link A B) X)) := by
  rw [read_project]
  funext k
  apply propext
  constructor
  · rintro ⟨hk,S,fit,hit⟩
    exact ⟨hk,S,fits_mono (fits_round fit) (fun i p j eq => p j (part j i eq)),hit⟩
  · rintro ⟨hk,S,fit,hit⟩
    exact ⟨hk,S,fits_mono fit (fun i p => p i rfl),hit⟩

/-- Descending order to match the physical recurrence. The order of this
    list may subsequently be permuted without changing any sum. -/
def columns (g : Nat → Nat) (t : Nat) : Nat → List Nat
  | 0 => []
  | l+1 => g (t+l) :: columns g t l

def rows (R : Nat → Nat → Prop) : List Nat → Mask → List Mask
  | [], X => [project R X]
  | b :: bs, X => rows R bs (erase X b) ++ if X b then rows R bs X else []

theorem rows_cons (R : Nat → Nat → Prop) (v : Mask → Nat) (b : Nat)
    (bs : List Nat) (X : Mask) :
    dot v (rows R (b :: bs) X) =
      dot v (rows R bs (erase X b)) + if X b then dot v (rows R bs X) else 0 := by
  rw [rows,dot_append]
  by_cases h : X b
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,dot]

theorem rows_swap (R : Nat → Nat → Prop) (v : Mask → Nat) (a b : Nat)
    (cs : List Nat) (X : Mask) :
    dot v (rows R (a :: b :: cs) X) = dot v (rows R (b :: a :: cs) X) := by
  by_cases same : a = b
  · rw [same]
  have swap : erase (erase X a) b = erase (erase X b) a :=
    funext fun i => propext ⟨fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩,fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩⟩
  have ba : erase X a b ↔ X b := ⟨fun p => p.1,fun p => ⟨p,Ne.symm same⟩⟩
  have ab : erase X b a ↔ X a := ⟨fun p => p.1,fun p => ⟨p,same⟩⟩
  simp only [rows_cons,swap,ba,ab]
  by_cases z : X a <;> by_cases y : X b <;> simp only [z,y,if_true,if_false] <;> omega

theorem rows_perm (R : Nat → Nat → Prop) (v : Mask → Nat) {xs ys : List Nat}
    (perm : xs.Perm ys) (X : Mask) :
    dot v (rows R xs X) = dot v (rows R ys X) := by
  induction perm generalizing X with
  | nil => rfl
  | cons b _ ih =>
    rw [rows_cons,rows_cons,ih,ih X]
  | swap a b cs => exact rows_swap _ _ _ _ _ _
  | trans _ _ ih ig => exact (ih X).trans (ig X)

def counts (H : Events) (t : Nat) (A : Groups) (X : Mask) := h H t (read A X)

theorem named_aux {A B : Groups} {g : Nat → Nat} (part : Refines H t A)
    (named : Labels H t l B g) (two : Two H t l) (X : Mask) :
    h H (t+l) (read B X) =
      dot (counts H t A) (rows (link A B) (columns g t l) X) := by
  induction l generalizing X with
  | zero =>
    rw [Nat.add_zero,columns,rows,dot,dot,Nat.add_zero]
    exact h_labels part B X
  | succ l ih =>
    have recEq := ih (fun k a b => named k a (by omega))
      (fun k a b => two k a (by omega))
    have gate := named (t+l) (by omega) (by omega)
    have gone : avoid (read B X) (H (t+l)) = read B (erase X (g (t+l))) := by
      funext i
      simp only [read,avoid,erase,gate i,ne_eq]
    have hit : includes (read B X) (H (t+l)) ↔ X (g (t+l)) := by
      obtain ⟨i,_,_,hi,_⟩ := two (t+l) (by omega) (by omega)
      constructor
      · intro all
        exact (gate i).mp hi ▸ (show X (B i) from all i hi)
      · intro x j hj
        change X (B j)
        rw [(gate j).mp hj]
        exact x
    rw [Nat.add_succ,h,gone,columns,rows_cons,recEq,recEq X,propext hit]

/-- A transfer query in arbitrary group labels, given just the incidences
    and a permutation of the marked columns in that labelling. -/
theorem named_transfer {W : Walk} {c : Nat} (legal : Legal W c) (endAt : t+l ≤ W.len)
    {A B : Groups} {g : Nat → Nat} {marked : List Nat}
    (part : Refines (moves W) t A) (named : Labels (moves W) t l B g)
    (perm : (columns g t l).Perm marked) (X : Mask) :
    counts (moves W) (t+l) B X =
      dot (counts (moves W) t A) (rows (link A B) marked X) :=
  (named_aux part named (walk_two legal endAt) X).trans (rows_perm _ _ perm X)

#print axioms rows_perm
#print axioms named_transfer

theorem dot_perm {I : Type} (v : I → Nat) {xs ys : List I} (perm : xs.Perm ys) :
    dot v xs = dot v ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [dot,dot,ih]
  | swap a b cs =>
    simp only [dot]
    omega
  | trans _ _ ih ig => exact ih.trans ig

def markedCost (v : Nat → Nat) (X : Mask) (marked : List Nat) :=
  dot (fun a => if X a then v a else 0) marked

theorem named_cost_aux {B : Groups} {g : Nat → Nat} (named : Labels H t l B g)
    (two : Two H t l) (w v : Nat → Nat)
    (weight : ∀ k, t ≤ k → k < t+l → w k = v (g k)) (X : Mask) :
    cost H w (t+l) (read B X) =
      cost H w t (read B X) + markedCost v X (columns g t l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have recEq := ih (fun k a b => named k a (by omega))
      (fun k a b => two k a (by omega)) (fun k a b => weight k a (by omega))
    have gate := named (t+l) (by omega) (by omega)
    have hit : includes (read B X) (H (t+l)) ↔ X (g (t+l)) := by
      obtain ⟨i,_,_,hi,_⟩ := two (t+l) (by omega) (by omega)
      constructor
      · intro all
        exact (gate i).mp hi ▸ (show X (B i) from all i hi)
      · intro x j hj
        change X (B j)
        rw [(gate j).mp hj]
        exact x
    have aligned : ∀ i, H (t+l) i → ∀ j, H (t+l) j → read B X i → read B X j := by
      intro i hi j hj
      simp only [read,(gate i).mp hi,(gate j).mp hj,imp_self]
    rw [Nat.add_succ,cost_step w aligned,recEq,propext hit,columns,
      weight (t+l) (by omega) (by omega)]
    simp only [markedCost,dot]
    omega

theorem named_cost {W : Walk} {c : Nat} (legal : Legal W c) (endAt : t+l ≤ W.len)
    {A B : Groups} {g : Nat → Nat} {marked : List Nat}
    (part : Refines (moves W) t A) (named : Labels (moves W) t l B g)
    (perm : (columns g t l).Perm marked) (w v : Nat → Nat)
    (weight : ∀ k, t ≤ k → k < t+l → w k = v (g k)) (X : Mask) :
    cost (moves W) w (t+l) (read B X) =
      cost (moves W) w t (read A (project (link A B) X)) + markedCost v X marked := by
  rw [named_cost_aux named (walk_two legal endAt) w v weight]
  unfold cost markedCost
  rw [← largest_labels part B X,dot_perm _ perm]

/-- The appropriate weights can always be chosen by evaluating one
    support-size function on events and on groups. -/
theorem named_weights {B : Groups} {g : Nat → Nat} (named : Labels H t l B g)
    (size : Domain 9 → Nat) (k : Nat) (lo : t ≤ k) (hi : k < t+l) :
    size (H k) = size (fun i => B i = g k) :=
  congrArg size (funext fun i => propext (named k lo hi i))

#print axioms named_cost
#print axioms named_weights


/-! ## Four gates and at most sixteen terms per row -/

/-- Two different men per block, all chosen men distinct across blocks. -/
theorem layer_width (sep : Separate H t l) (two : Two H t l) : l ≤ 4 := by
  have paired (r : Fin l) := two (t+r.val) (by omega) (by omega)
  let a (r) := choose (paired r)
  let b (r) := choose (choose_spec (paired r))
  have pair (r : Fin l) : a r ≠ b r ∧ H (t+r.val) (a r) ∧ H (t+r.val) (b r) :=
    choose_spec (choose_spec (paired r))
  have unique (r s : Fin l) (i : Fin 9) (x : H (t+r.val) i) (y : H (t+s.val) i) :
      r = s := by
    have e := (blocks sep (t+r.val) (by omega) (by omega) i).mp x
    have f := (blocks sep (t+s.val) (by omega) (by omega) i).mp y
    exact Fin.ext (by omega)
  let f (i : Fin (2*l)) :=
    if h : i.val < l then a ⟨i.val,h⟩ else b ⟨i.val-l,by omega⟩
  have size : 2*l ≤ 9 := by
    apply fin_size_bound f
    intro i j eq
    unfold f at eq
    split at eq <;> split at eq
    · rename_i hi hj
      have q := unique ⟨i.val,hi⟩ ⟨j.val,hj⟩ _ (pair _).2.1 (eq.symm ▸ (pair _).2.1)
      have p := congrArg Fin.val q
      exact Fin.ext p
    · rename_i hi hj
      have q := unique ⟨i.val,hi⟩ ⟨j.val-l,by omega⟩ _ (pair _).2.1 (eq.symm ▸ (pair _).2.2)
      exact False.elim ((pair _).1 (eq.trans (congrArg b q.symm)))
    · rename_i hi hj
      have q := unique ⟨i.val-l,by omega⟩ ⟨j.val,hj⟩ _ (pair _).2.2 (eq.symm ▸ (pair _).2.1)
      exact False.elim ((pair _).1 (eq.symm.trans (congrArg b q)))
    · have q := unique ⟨i.val-l,by omega⟩ ⟨j.val-l,by omega⟩ _ (pair _).2.2
        (eq.symm ▸ (pair _).2.2)
      have p : i.val-l = j.val-l := congrArg Fin.val q
      exact Fin.ext (by omega)
  omega

theorem columns_length (g : Nat → Nat) (t l : Nat) : (columns g t l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [columns,List.length_cons,ih]

theorem rows_size (R : Nat → Nat → Prop) (marked : List Nat) (X : Mask) :
    (rows R marked X).length ≤ 2^marked.length := by
  induction marked generalizing X with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [rows,List.length_append,List.length_cons,Nat.pow_succ]
    have m := ih (erase X b)
    have k := ih X
    split
    · omega
    · rw [List.length_nil]
      omega

theorem sixteen {W : Walk} {c : Nat} (legal : Legal W c) (endAt : t+l ≤ W.len)
    (sep : Separate (moves W) t l) (R : Nat → Nat → Prop)
    {g : Nat → Nat} {marked : List Nat} (perm : (columns g t l).Perm marked) (X : Mask) :
    (rows R marked X).length ≤ 16 := by
  have low := layer_width sep (walk_two legal endAt)
  have len := perm.length_eq
  rw [columns_length] at len
  have m := rows_size R marked X
  rw [← len] at m
  have cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp at m <;> omega

#print axioms sixteen

/-! ## The simultaneous principal-support data used for the small queries -/

/-- Intersection of every filter containing k. Only read this for k < t. -/
def principal (H : Events) (t k j : Nat) :=
  j < t ∧ ∀ S, Fits H S t (fun _ => True) → S k → S j

def support (H : Events) (t k : Nat) : Domain 9 :=
  fun i => ∃ j, principal H t k j ∧ H j i

theorem principal_self (H : Events) (hk : k < t) : principal H t k k :=
  ⟨hk,fun _ _ hit => hit⟩

theorem principal_fits (H : Events) (t k : Nat) :
    Fits H (principal H t k) t (support H t k) := by
  intro j hj p i hi
  exact ⟨⟨j,p,hi⟩,fun r jr rt hr => ⟨rt,fun S fit sk =>
    (fit j hj (p.2 S fit sk) i hi).2 r jr rt hr⟩⟩

theorem support_whole {i j : Fin 9} (eq : last H t j = last H t i)
    (used : support H t k i) : support H t k j := by
  obtain ⟨r,p,m⟩ := used
  exact (fits_round (principal_fits H t k) r p.1 p i m).1 j eq

theorem largest_iff (H : Events) (t k : Nat) (D : Domain 9) :
    largest H t D k ↔ k < t ∧ includes D (support H t k) := by
  constructor
  · rintro ⟨hk,S,fit,sk⟩
    refine ⟨hk,?_⟩
    rintro i ⟨j,p,m⟩
    have full := fits_mono (E := fun _ => True) fit (fun _ _ => trivial)
    exact (fit j p.1 (p.2 S full sk) i m).1
  · rintro ⟨hk,inc⟩
    exact ⟨hk,principal H t k,fits_mono (principal_fits H t k) inc,principal_self H hk⟩

theorem cost_by_support (H : Events) (w : Nat → Nat) (t : Nat) (D : Domain 9) :
    cost H w t D = sumN (fun k => if includes D (support H t k) then w k else 0) t := by
  unfold cost
  apply sumN_congr
  intro k hk
  simp only [largest_iff,hk,true_and]

/-- Extend an old filter with the last event. -/
theorem include_last (fit : Fits H S t (fun _ => True)) :
    Fits H (fun j => j = t ∨ S j) (t+1) (fun _ => True) := by
  intro j hj sel i hi
  refine ⟨trivial,?_⟩
  intro r jr rt hr
  by_cases eq : r = t
  · exact .inl eq
  have sj : S j := sel.resolve_left (by omega)
  exact .inr ((fit j (by omega) sj i hi).2 r jr (by omega) hr)

theorem principal_earlier {j : Nat} (hj : j < t) :
    principal H (t+1) k j ↔ principal H t k j := by
  constructor
  · intro p
    refine ⟨hj,?_⟩
    intro S fit sk
    exact (p.2 _ (include_last fit) (.inr sk)).resolve_left (by omega)
  · intro p
    exact ⟨by omega,fun S fit sk => p.2 S (restriction fit) sk⟩

theorem principal_meets (hk : k < t) :
    principal H (t+1) k t ↔ ∃ i, support H t k i ∧ H t i := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro disj
    have fit : Fits H (principal H t k) (t+1) (fun _ => True) := by
      intro j _ s i hi
      refine ⟨trivial,?_⟩
      intro r jr rt hr
      by_cases eq : r = t
      · subst r
        exact False.elim (disj ⟨i,⟨j,s,hi⟩,hr⟩)
      exact (principal_fits H t k j s.1 s i hi).2 r jr (by omega) hr
    exact (Nat.lt_irrefl t) (p.2 _ fit (principal_self H hk)).1
  · rintro ⟨i,⟨j,p,m⟩,hit⟩
    refine ⟨by omega,?_⟩
    intro S fit sk
    have sj := p.2 S (restriction fit) sk
    have jt := p.1
    exact (fit j (by omega) sj i m).2 t jt (by omega) hit

theorem support_grow (hk : k < t) (i : Fin 9) :
    support H (t+1) k i ↔
      support H t k i ∨ (H t i ∧ ∃ j, support H t k j ∧ H t j) := by
  constructor
  · rintro ⟨j,p,m⟩
    have len := p.1
    by_cases eq : j = t
    · subst j
      exact .inr ⟨m,(principal_meets hk).mp p⟩
    exact .inl ⟨j,(principal_earlier (by omega)).mp p,m⟩
  · rintro (⟨j,p,m⟩ | ⟨m,hit⟩)
    · exact ⟨j,(principal_earlier p.1).mpr p,m⟩
    · exact ⟨t,(principal_meets hk).mpr hit,m⟩

theorem support_new (H : Events) (t : Nat) : support H (t+1) t = H t := by
  funext i
  apply propext
  constructor
  · rintro ⟨j,p,m⟩
    have fit : Fits H (fun k => k = t) (t+1) (fun _ => True) := by
      intro k _ eq i _
      exact ⟨trivial,fun r kr rt => by omega⟩
    have eq : j = t := p.2 _ fit rfl
    exact eq ▸ m
  · exact fun m => ⟨t,principal_self H (by omega),m⟩

#print axioms cost_by_support
#print axioms support_grow
#print axioms support_new

/-! ## Count on the ordered subsequence of a filter -/

/-- The retained events in physical order; an omitted event is deleted,
    not replaced by an empty event, which would double a count. -/
def kept (H : Events) (F : Nat → Prop) : Nat → List (Domain 9)
  | 0 => []
  | t+1 => if F t then kept H F t ++ [H t] else kept H F t

def run (events : List (Domain 9)) := events.foldl step (fun _ => 1)

theorem run_all (H : Events) (t : Nat) : run (kept H (fun _ => True) t) = h H t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [kept,if_pos trivial,h_step,← ih]
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]

def Covers (H : Events) (F : Nat → Prop) (t : Nat) (D : Domain 9) :=
  ∀ S, Fits H S t D → ∀ k, k < t → S k → F k

def Agree (H : Events) (F : Nat → Prop) (t : Nat) (D E : Domain 9) :=
  ∀ k, k < t → F k → ∀ i, H k i → (D i ↔ E i)

variable {F : Nat → Prop}

theorem covers_omit (cover : Covers H F (t+1) D) :
    Covers H F t (avoid D (H t)) := by
  intro S fit k hk sk
  have up : Fits H (fun r => r < t ∧ S r) (t+1) D := by
    rintro r _ ⟨rt,sr⟩ i hi
    obtain ⟨⟨di,no⟩,later⟩ := fit r rt sr i hi
    refine ⟨di,?_⟩
    intro j rj jt hj
    have ne : j ≠ t := by rintro rfl; contradiction
    exact ⟨by omega,later j rj (by omega) hj⟩
  exact cover _ up k (by omega) ⟨hk,sk⟩

theorem covers_include (cover : Covers H F (t+1) D) (inc : includes D (H t)) :
    Covers H F t D := by
  intro S fit k hk sk
  have up : Fits H (fun r => r = t ∨ S r) (t+1) D := by
    intro r rt sel i hi
    by_cases eq : r = t
    · subst r
      exact ⟨inc i hi,fun j rj jt => by omega⟩
    obtain ⟨di,later⟩ := fit r (by omega) (sel.resolve_left eq) i hi
    refine ⟨di,?_⟩
    intro j rj jt hj
    by_cases endJ : j = t
    · exact .inl endJ
    · exact .inr (later j rj (by omega) hj)
  exact cover _ up k (by omega) (.inr sk)

/-- All counts supported on D survive deleting the complement of a filter
    containing all the D-supported filters. The retained events can be
    queried on any E that agrees with D on the retained men. -/
theorem run_filter (fit : Fits H F t (fun _ => True)) (cover : Covers H F t D)
    (agree : Agree H F t D E) :
    h H t D = run (kept H F t) E := by
  induction t generalizing D E with
  | zero => rfl
  | succ t ih =>
    rw [h,kept]
    by_cases yes : F t
    · rw [if_pos yes]
      have append : run (kept H F t ++ [H t]) = step (run (kept H F t)) (H t) := by
        simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have equiv : includes D (H t) ↔ includes E (H t) :=
        ⟨fun p i hi => (agree t (by omega) yes i hi).mp (p i hi),
         fun p i hi => (agree t (by omega) yes i hi).mpr (p i hi)⟩
      have same : Agree H F t (avoid D (H t)) (avoid E (H t)) :=
        fun k hk fk i hi => and_congr (agree k (by omega) fk i hi) Iff.rfl
      rw [append,step,ih (restriction fit) (covers_omit cover) same,← propext equiv]
      by_cases inc : includes D (H t)
      · rw [if_pos inc,if_pos inc,ih (restriction fit) (covers_include cover inc)
          (show Agree H F t D E from fun k hk => agree k (by omega))]
      · rw [if_neg inc,if_neg inc]
    · have no : ¬ includes D (H t) := by
        intro inc
        obtain ⟨_,S,good,hit⟩ := (largest_top H t D).mpr inc
        exact yes (cover S good t (by omega) hit)
      rw [if_neg yes,if_neg no,Nat.add_zero]
      apply ih (restriction fit) (covers_omit cover)
      intro k hk fk i hi
      have miss : ¬ H t i := fun m => yes ((fit k (by omega) fk i hi).2 t hk (by omega) m)
      exact (and_iff_left miss).trans (agree k (by omega) fk i hi)

/-- Every subquery of D has the same count on the single ordered
    subsequence made of the largest D-supported filter. -/
theorem restrict_all (H : Events) (t : Nat) (D E : Domain 9) (sub : includes D E) :
    h H t E = run (kept H (largest H t D) t) E := by
  refine run_filter (fits_mono (largest_fits H t D) (fun _ _ => trivial)) ?_ ?_
  · exact fun S fit k hk sk => ⟨hk,S,fits_mono fit sub,sk⟩
  · exact fun _ _ _ _ _ => Iff.rfl

theorem restrict_full (H : Events) (t : Nat) (D : Domain 9) :
    h H t D = run (kept H (largest H t D) t) (fun _ => True) := by
  refine run_filter (fits_mono (largest_fits H t D) (fun _ _ => trivial)) ?_ ?_
  · exact fun S fit k hk sk => ⟨hk,S,fit,sk⟩
  · exact fun k hk fk i hi => iff_true_intro ((largest_fits H t D k hk fk i hi).1)

#print axioms run_all
#print axioms restrict_all
#print axioms restrict_full


theorem largest_omit (hk : k < t) (no : ¬ includes D (H t)) :
    largest H (t+1) D k ↔ largest H t (avoid D (H t)) k := by
  constructor
  · rintro ⟨_,S,fit,hit⟩
    have neg : ¬S t := fun st => no ((largest_top _ _ _).mp ⟨by omega,S,fit,st⟩)
    exact ⟨hk,S,omission fit neg,hit⟩
  · rintro ⟨_,S,fit,hit⟩
    have c : Covers H (largest H (t+1) D) (t+1) D :=
      fun T good r hr tr => ⟨hr,T,good,tr⟩
    exact covers_omit c S fit k hk hit

theorem cost_recur (H : Events) (w : Nat → Nat) (t : Nat) (D : Domain 9) :
    cost H w (t+1) D =
      if includes D (H t) then cost H w t D + w t else cost H w t (avoid D (H t)) := by
  by_cases inc : includes D (H t)
  · rw [if_pos inc,cost_step w (fun _ _ j hj _ => inc j hj),if_pos inc]
  · rw [if_neg inc]
    unfold cost
    rw [sumN]
    simp only [largest_top,if_neg inc,Nat.add_zero]
    apply sumN_congr
    intro k hk
    simp only [largest_omit hk inc]

def costOp (size : Domain 9 → Nat) (v : Domain 9 → Nat) (A : Domain 9) : Domain 9 → Nat :=
  fun D => if includes D A then v D + size A else v (avoid D A)

def runCost (size : Domain 9 → Nat) (events : List (Domain 9)) :=
  events.foldl (costOp size) (fun _ => 0)

theorem runCost_filter (size : Domain 9 → Nat) (fit : Fits H F t (fun _ => True))
    (cover : Covers H F t D) (agree : Agree H F t D E) :
    cost H (size ∘ H) t D = runCost size (kept H F t) E := by
  induction t generalizing D E with
  | zero => rfl
  | succ t ih =>
    rw [cost_recur,kept]
    by_cases yes : F t
    · rw [if_pos yes]
      have append : runCost size (kept H F t ++ [H t]) =
          costOp size (runCost size (kept H F t)) (H t) := by
        simp only [runCost,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have equiv : includes D (H t) ↔ includes E (H t) :=
        ⟨fun p i hi => (agree t (by omega) yes i hi).mp (p i hi),
         fun p i hi => (agree t (by omega) yes i hi).mpr (p i hi)⟩
      have same : Agree H F t (avoid D (H t)) (avoid E (H t)) :=
        fun k hk fk i hi => and_congr (agree k (by omega) fk i hi) Iff.rfl
      rw [append,costOp,ih (restriction fit) (covers_omit cover) same,← propext equiv]
      by_cases inc : includes D (H t)
      · rw [if_pos inc,if_pos inc,ih (restriction fit) (covers_include cover inc)
          (show Agree H F t D E from fun k hk => agree k (by omega))]
        rfl
      · rw [if_neg inc,if_neg inc]
    · have no : ¬ includes D (H t) := by
        intro inc
        obtain ⟨_,S,good,hit⟩ := (largest_top H t D).mpr inc
        exact yes (cover S good t (by omega) hit)
      rw [if_neg yes,if_neg no]
      apply ih (restriction fit) (covers_omit cover)
      intro k hk fk i hi
      have miss : ¬ H t i := fun m => yes ((fit k (by omega) fk i hi).2 t hk (by omega) m)
      exact (and_iff_left miss).trans (agree k (by omega) fk i hi)

theorem restrict_cost_all (size : Domain 9 → Nat) (H : Events) (t : Nat)
    (D E : Domain 9) (sub : includes D E) :
    cost H (size ∘ H) t E = runCost size (kept H (largest H t D) t) E := by
  refine runCost_filter size (fits_mono (largest_fits H t D) (fun _ _ => trivial)) ?_ ?_
  · exact fun S fit k hk sk => ⟨hk,S,fits_mono fit sub,sk⟩
  · exact fun _ _ _ _ _ => Iff.rfl

theorem runCost_all (size : Domain 9 → Nat) (H : Events) (t : Nat) (D : Domain 9) :
    cost H (size ∘ H) t D = runCost size (kept H (fun _ => True) t) D :=
  runCost_filter size (fun _ _ _ _ _ => ⟨trivial,fun _ _ _ _ => trivial⟩)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => Iff.rfl)

#print axioms restrict_cost_all
#print axioms runCost_all


theorem costOp_comm (size : Domain 9 → Nat) (v : Domain 9 → Nat) (A B : Domain 9)
    (disj : ∀ i, A i → ¬ B i) :
    costOp size (costOp size v A) B = costOp size (costOp size v B) A := by
  funext D
  have swap : avoid (avoid D B) A = avoid (avoid D A) B :=
    funext fun i => propext ⟨fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩,fun p => ⟨⟨p.1.1,p.2⟩,p.1.2⟩⟩
  have ia : includes (avoid D B) A ↔ includes D A :=
    ⟨fun p i hi => (p i hi).1,fun p i hi => ⟨p i hi,disj i hi⟩⟩
  have ib : includes (avoid D A) B ↔ includes D B :=
    ⟨fun p i hi => (p i hi).1,fun p i hi => ⟨p i hi,fun h => disj i h hi⟩⟩
  simp only [costOp,swap,ia,ib]
  by_cases a : includes D A <;> by_cases b : includes D B <;>
    simp only [a,b,if_true,if_false] <;> omega

theorem canonical_rows (R : Nat → Nat → Prop) (t l : Nat) (X : Mask) :
    rows R (columns Nat.succ t l) X = row R t l X := by
  induction l generalizing X with
  | zero => rfl
  | succ l ih =>
    rw [columns,rows,row,ih,ih X]

/-- Simultaneous count and cost signature of the very same subsequence.
    The full query on this subsequence gives the h(D) being bounded. -/
theorem simultaneous (size : Domain 9 → Nat) (H : Events) (t : Nat) (D : Domain 9) :
    let K := kept H (largest H t D) t
    h H t D = run K (fun _ => True) ∧
      ∀ E, includes D E → h H t E = run K E ∧
        cost H (size ∘ H) t E = runCost size K E :=
  ⟨restrict_full H t D,fun E sub => ⟨restrict_all H t D E sub,restrict_cost_all size H t D E sub⟩⟩

#print axioms canonical_rows
#print axioms costOp_comm
#print axioms simultaneous


/-! ## The group update with remainders -/

def Idle (H : Events) (t l : Nat) (i : Fin 9) :=
  ∀ k, t ≤ k → k < t+l → ¬H k i

theorem idle_last (idle : Idle H t l i) : last H (t+l) i = last H t i := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have no := idle (t+l) (by omega) (by omega)
    rw [Nat.add_succ]
    simp only [last,if_neg no]
    exact ih (fun k a b => idle k a (by omega))

/-- A valid old grouping remains valid after making one group per marked
    block and keeping untouched remnants separated by old label.
    Any relabelling preserving these two properties is permitted. -/
theorem refines_next {A B : Groups} {g : Nat → Nat} (sep : Separate H t l)
    (part : Refines H t A) (named : Labels H t l B g)
    (residual : ∀ i j, Idle H t l i → Idle H t l j → B i = B j → A i = A j) :
    Refines H (t+l) B := by
  intro i j same
  by_cases idle : Idle H t l i
  · have other : Idle H t l j := by
      intro k lo hi move
      exact idle k lo hi ((named k lo hi i).mpr (same.trans ((named k lo hi j).mp move)))
    rw [idle_last idle,idle_last other]
    exact part i j (residual i j idle other same)
  · have someMove : ∃ k, t ≤ k ∧ k < t+l ∧ H k i := by
      apply Classical.byContradiction
      exact fun none => idle (fun k lo hi move => none ⟨k,lo,hi,move⟩)
    obtain ⟨k,lo,hi,move⟩ := someMove
    have hit := (named k lo hi j).mpr (same.symm.trans ((named k lo hi i).mp move))
    rw [(blocks sep k lo hi i).mp move,(blocks sep k lo hi j).mp hit]

theorem initial_refines (H : Events) (A : Groups) : Refines H 0 A :=
  fun _ _ _ => rfl

#print axioms refines_next

end
end MarriageChain.Nine.Layer
