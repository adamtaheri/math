import Init

/-!
Prepared using OpenAI Codex under the author’s direction.
A fixed-depth coverage theorem for prefix automorphism pruning. The eight
boundary groups are padded by inactive zero columns and rows. The new gates
are marked columns. Positive unmarked columns are idle remainders.

The hypotheses below concern *unpruned*, one-layer coverage and ancestry of
stored permutations. They do not assume that any representative passes an
orbit comparison, that a routing is invariant, that a stored list is complete
or closed under composition, or that a merged history has a unique routing.
-/

namespace OrbitCoverage
abbrev Slot := Fin 8

structure Perm where
  f : Slot → Slot
  b : Slot → Slot
  left : ∀ i, b (f i) = i
  right : ∀ i, f (b i) = i

def Perm.one : Perm := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def Perm.inv (p : Perm) : Perm := ⟨p.b,p.f,p.right,p.left⟩
def Perm.comp (p q : Perm) : Perm :=
  ⟨fun i => p.f (q.f i), fun i => q.b (p.b i),
    fun i => by rw [p.left,q.left], fun i => by rw [q.right,p.right]⟩

structure Layer where
  marked : Slot → Prop
  count : Slot → Slot → Nat

abbrev History := Nat → Layer

/-- Transport old groups along p and new groups along q. Counts include
    all idle remainders. This is stronger than a binary incidence test. -/
structure Align (A B : Layer) (p q : Perm) : Prop where
  mark : ∀ j, B.marked (q.f j) ↔ A.marked j
  cells : ∀ i j, B.count (p.f i) (q.f j) = A.count i j

def move (A : Layer) (p : Perm) : Layer :=
  ⟨A.marked, fun i j => A.count (p.b i) j⟩

/-- Preserve multiplicity by recording every possible column ordering.
    A multiset key may ignore inactive slots and unmarked columns. -/
abbrev Word := Slot → Option (Slot → Nat)
noncomputable def columns (A : Layer) (q : Perm) : Word := by
  classical
  exact fun j => if A.marked (q.f j) then some (fun i => A.count i (q.f j)) else none

def arrangements (A : Layer) : Word → Prop := fun w => ∃ q, columns A q = w
abbrev Key := (Word → Prop) → Nat
def rank (K : Key) (A : Layer) := K (arrangements A)

variable {A B C : Layer} {p q r s : Perm}

theorem Align.symm (h : Align A B p q) : Align B A p.inv q.inv := by
  constructor
  · intro j
    have m := (h.mark (q.b j)).symm
    rw [q.right] at m
    exact m
  · intro i j
    have m := (h.cells (p.b i) (q.b j)).symm
    rw [p.right,q.right] at m
    exact m

theorem Align.comp (h : Align A B p q) (k : Align B C r s) :
    Align A C (r.comp p) (s.comp q) :=
  ⟨fun j => (k.mark _).trans (h.mark j), fun i j => (k.cells _ _).trans (h.cells i j)⟩

theorem Align.transport (h : Align A B Perm.one q) (u : Perm) :
    columns B (q.comp u) = columns A u := by
  classical
  funext j
  have m : B.marked (q.f (u.f j)) ↔ A.marked (u.f j) := h.mark _
  have c : (fun i => B.count i (q.f (u.f j))) = (fun i => A.count i (u.f j)) :=
    funext fun i => h.cells i _
  simp only [columns, Perm.comp, m, c]

theorem rank_eq (K : Key) (h : Align A B Perm.one q) : rank K B = rank K A := by
  apply congrArg K
  funext w
  apply propext
  constructor
  · rintro ⟨u,eq⟩
    have rev : Align B A Perm.one q.inv := h.symm
    exact ⟨q.inv.comp u, (rev.transport u).trans eq⟩
  · rintro ⟨u,eq⟩
    exact ⟨q.comp u, (h.transport u).trans eq⟩

/-- Even if the generator sorts the new groups differently, the changed
    tuple has the same rank as the row-permuted version being compared. -/
theorem changed_rank (K : Key) (old : Align A B p q)
    (next : Align A C (r.comp p) s) :
    rank K C = rank K (move B r) := by
  have rel := old.symm.comp next
  apply rank_eq K (q := s.comp q.inv)
  constructor
  · exact rel.mark
  · intro i j
    have eq := rel.cells (r.b i) j
    change C.count (r.f (p.f (p.b (r.b i)))) _ = _ at eq
    rw [p.right,r.right] at eq
    exact eq

/-- A prefix isomorphism fixes the source at time 0 and induces p on
    the current boundary. Earlier boundary labellings are existential. -/
inductive Maps (H J : History) : Nat → Perm → Prop where
  | root : Maps H J 0 Perm.one
  | extend {n p q} : Maps H J n p → Align (H n) (J n) p q → Maps H J (n+1) q

def Same (H J : History) (n : Nat) := ∀ t, t < n → H t = J t
variable {H J L : History} {n : Nat}

theorem Maps.comp (h : Maps H J n p) (k : Maps J L n q) :
    Maps H L n (q.comp p) := by
  induction h generalizing q with
  | root => cases k; exact .root
  | extend old layer ih =>
      cases k with
      | extend prev now => exact .extend (ih prev) (layer.comp now)

theorem Maps.copy {F G : History} (h : Maps H J n p)
    (left : Same H F n) (right : Same J G n) : Maps F G n p := by
  induction h with
  | root => exact .root
  | @extend t u v prev now ih =>
      refine .extend (ih (fun i hi => left i (Nat.lt_succ_of_lt hi))
        (fun i hi => right i (Nat.lt_succ_of_lt hi))) ?_
      rw [← left t (Nat.lt_succ_self t), ← right t (Nat.lt_succ_self t)]
      exact now

abbrev Store := History → Nat → Perm → Prop
/-- The identity shortcut needs only identity ancestry. The general recursive
    step pairs equal transformed columns, separately for marked and idle
    outputs. This implication is used in the parent direction only. -/
structure Ancestry (S : Store) : Prop where
  source : ∀ H p, S H 0 p → p = Perm.one
  layer : ∀ H n q, S H (n+1) q → ∃ p, S H n p ∧ Align (H n) (H n) p q

theorem lifts {S : Store} (anc : Ancestry S) (saved : S H n p) : Maps H H n p := by
  induction n generalizing p with
  | zero => rw [anc.source _ _ saved]; exact .root
  | succ n ih =>
      obtain ⟨a,ha,same⟩ := anc.layer _ _ _ saved
      exact .extend (ih ha) same


/-- A fixed underlying layered history A of depth d. Raw n H means the
    first n layers are a numerically and physically available prefix before
    any orbit comparisons. Extension is requested with each identification
    of old groups. The generator may choose its own ordering of new groups. -/
abbrev Raw := Nat → History → Prop
structure Available (A : History) (d : Nat) (raw : Raw) : Prop where
  root : ∃ H, raw 0 H
  extend : ∀ n, n < d → ∀ H p, raw n H → Maps A H n p →
    ∃ J q, Same H J n ∧ raw (n+1) J ∧ Align (A n) (J n) p q

def Optimal (K : Key) (n : Nat) (H : History) :=
  ∀ i, i < n → ∀ p, Maps H H i p → rank K (H i) ≤ rank K (move (H i) p)

def Passes (K : Key) (S : Store) (n : Nat) (H : History) :=
  ∀ i, i < n → ∀ p, S H i p → ¬ rank K (move (H i) p) < rank K (H i)

private theorem minimum {α : Type} (P : α → Prop) (f : α → Nat)
    (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have bounded (b : Nat) (x : α) (hx : P x) (eq : f x = b) :
      ∃ m, P m ∧ ∀ y, P y → f m ≤ f y := by
    induction b using Nat.strongRecOn generalizing x with
    | ind b ih =>
      by_cases h : ∃ y, P y ∧ f y < f x
      · obtain ⟨y,hy,lt⟩ := h
        rw [eq] at lt
        exact ih _ lt y hy rfl
      · exact ⟨x,hx, fun y hy => Nat.le_of_not_gt fun lt => h ⟨y,hy,lt⟩⟩
  obtain ⟨x,hx⟩ := ex
  exact bounded (f x) x hx rfl

variable {W : History} {d : Nat} {raw : Raw}

/-- Minimize a single next-layer tuple over *all* identifications of a
    fixed prefix. A smaller tuple obtained by any prefix automorphism
    would again be the tuple of an actual generated extension. -/
theorem optimal_step (K : Key) (ok : Available W d raw)
    (before : n < d) (here : raw n H) (emb : Maps W H n p) (best : Optimal K n H) :
    ∃ J q, Same H J n ∧ raw (n+1) J ∧ Maps W J (n+1) q ∧ Optimal K (n+1) J := by
  let candidate (J : History) := ∃ u v, Maps W H n u ∧ Same H J n ∧ raw (n+1) J ∧
    Align (W n) (J n) u v
  have ex : ∃ J, candidate J := by
    obtain ⟨J,q,same,israw,matchLayer⟩ := ok.extend n before H p here emb
    exact ⟨J,p,q,emb,same,israw,matchLayer⟩
  obtain ⟨J,⟨u,v,old,same,israw,align⟩,low⟩ :=
    minimum candidate (fun L => rank K (L n)) ex
  have emb' : Maps W J n u := old.copy (fun _ _ => rfl) same
  refine ⟨J,v,same,israw,.extend emb' align,?_⟩
  intro i hi a symm
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
  · have prefixSame : Same J H i := fun j hj => (same j (Nat.lt_trans hj lt)).symm
    have av := best i lt a (symm.copy prefixSame prefixSame)
    rw [same i lt] at av
    exact av
  · subst i
    have back : Same J H n := fun j hj => (same j hj).symm
    have auto : Maps H H n a := symm.copy back back
    have moved := old.comp auto
    obtain ⟨L,q,same',israw',align'⟩ := ok.extend n before H _ here moved
    have le : rank K (J n) ≤ rank K (L n) :=
      low L ⟨a.comp u,q,moved,same',israw',align'⟩
    rw [changed_rank K align align'] at le
    exact le

theorem representative (K : Key) (ok : Available W d raw) (le : n ≤ d) :
    ∃ H p, raw n H ∧ Maps W H n p ∧ Optimal K n H := by
  induction n with
  | zero =>
      obtain ⟨H,start⟩ := ok.root
      exact ⟨H,Perm.one,start,.root,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
      obtain ⟨H,p,here,emb,best⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨J,q,_,raw',emb',best'⟩ := optimal_step K ok le here emb best
      exact ⟨J,q,raw',emb',best'⟩

/-- Every unpruned high history subject to one-step coverage has an
    isomorphic full-depth representative passing all the stored tests. -/
theorem coverage (K : Key) {S : Store} (anc : Ancestry S) (ok : Available W d raw) :
    ∃ H p, raw d H ∧ Maps W H d p ∧ Passes K S d H := by
  obtain ⟨H,p,avail,emb,opt⟩ := representative K ok (Nat.le_refl d)
  exact ⟨H,p,avail,emb,fun i hi a saved => Nat.not_lt_of_ge (opt i hi a (lifts anc saved))⟩

#print axioms changed_rank
#print axioms lifts
#print axioms optimal_step
#print axioms representative
#print axioms coverage

/-! ## Why the numerical quantities do not depend on an embedding

A supported filter can be represented by a sequence of active boundary
subsets. At a marked column choose whether to select the gate, forcing
selection whenever active inputs arrive. At idle columns simply carry
activity through. Forbid activity outside the domain at the last boundary.
A cost atom records one input to a selected gate. -/

abbrev Frame := Nat → Perm
def Related (H J : History) (n : Nat) (g : Frame) :=
  ∀ i, i < n → Align (H i) (J i) (g i) (g (i+1))

theorem frame_of_maps (h : Maps H J n p) : ∃ g, Related H J n g ∧ g 0 = Perm.one ∧ g n = p := by
  induction h with
  | root => exact ⟨fun _ => Perm.one,fun i hi => False.elim (Nat.not_lt_zero _ hi),rfl,rfl⟩
  | @extend n u v prev cur ih =>
      obtain ⟨g,hg,zero,hp⟩ := ih
      let f := fun t => if t ≤ n then g t else v
      have lo (t) (ht : t ≤ n) : f t = g t := if_pos ht
      have last : f (n+1) = v := if_neg (Nat.not_succ_le_self n)
      refine ⟨f,?_,(lo 0 (Nat.zero_le n)).trans zero,last⟩
      intro i hi
      have le := Nat.le_of_lt_succ hi
      rw [lo i le]
      rcases Nat.lt_or_eq_of_le le with lt|eq
      · rw [lo (i+1) lt]
        exact hg i lt
      · subst i
        rw [last,hp]
        exact cur

abbrev Subset := Slot → Prop
abbrev Trace := Nat → Subset
def pushed (p : Perm) (D : Subset) : Subset := fun i => D (p.b i)
def rename (g : Frame) (X : Trace) : Trace := fun t => pushed (g t) (X t)
def reverseFrame (g : Frame) : Frame := fun t => (g t).inv

def Fits (H : History) (n : Nat) (D : Subset) (X : Trace) :=
  (∀ i, ¬ X 0 i) ∧
  (∀ t, n < t → ∀ i, ¬ X t i) ∧
  (∀ i, X n i → D i) ∧
  ∀ t, t < n →
    (∀ i j, X t i → 0 < (H t).count i j → X (t+1) j) ∧
    (∀ j, X (t+1) j → ¬ (H t).marked j → ∃ i, X t i ∧ 0 < (H t).count i j)

abbrev Atom := Nat × Slot × Slot × Nat
def Charged (H : History) (n : Nat) (X : Trace) (a : Atom) :=
  a.1 < n ∧ (H a.1).marked a.2.2.1 ∧ X (a.1+1) a.2.2.1 ∧
    a.2.2.2 < (H a.1).count a.2.1 a.2.2.1
def transport (g : Frame) (a : Atom) : Atom :=
  (a.1, (g a.1).f a.2.1, (g (a.1+1)).f a.2.2.1, a.2.2.2)

variable {g : Frame} {X : Trace} {D : Subset}

theorem fits_forward (rel : Related H J n g) (ok : Fits H n D X) :
    Fits J n (pushed (g n) D) (rename g X) := by
  refine ⟨fun i => ok.1 _,fun t ht i => ok.2.1 t ht _,fun i => ok.2.2.1 _,?_⟩
  intro t ht
  have h := rel t ht
  have back := h.symm
  constructor
  · intro i j active edge
    have eq : (H t).count ((g t).b i) ((g (t+1)).b j) = (J t).count i j :=
      back.cells i j
    exact (ok.2.2.2 t ht).1 _ _ active (eq.symm ▸ edge)
  · intro j active idle
    have clean : ¬ (H t).marked ((g (t+1)).b j) := fun m => idle ((back.mark j).mp m)
    obtain ⟨i,yes,c⟩ := (ok.2.2.2 t ht).2 _ active clean
    have e := h.cells i ((g (t+1)).b j)
    rw [(g (t+1)).right] at e
    refine ⟨(g t).f i,?_,e.symm ▸ c⟩
    change X t ((g t).b ((g t).f i))
    rwa [(g t).left]

theorem undo (g : Frame) (X : Trace) : rename (reverseFrame g) (rename g X) = X := by
  funext t i
  change X t ((g t).b ((g t).f i)) = X t i
  rw [(g t).left]

theorem fits_iff (rel : Related H J n g) :
    Fits H n D X ↔ Fits J n (pushed (g n) D) (rename g X) := by
  refine ⟨fits_forward rel,?_⟩
  intro y
  have rev : Related J H n (reverseFrame g) := fun t ht => (rel t ht).symm
  have z := fits_forward rev y
  have dd : pushed ((reverseFrame g) n) (pushed (g n) D) = D := by
    funext i
    change D ((g n).b ((g n).f i)) = D i
    rw [(g n).left]
  rwa [dd,undo] at z

theorem charged_iff (rel : Related H J n g) (a : Atom) :
    Charged H n X a ↔ Charged J n (rename g X) (transport g a) := by
  rcases a with ⟨t,i,j,k⟩
  change (t < n ∧ (H t).marked j ∧ X (t+1) j ∧ k < (H t).count i j) ↔
    (t < n ∧ (J t).marked ((g (t+1)).f j) ∧ X (t+1) ((g (t+1)).b ((g (t+1)).f j)) ∧
         k < (J t).count ((g t).f i) ((g (t+1)).f j))
  by_cases lt : t < n
  · rw [(rel t lt).mark j, (g (t+1)).left, (rel t lt).cells i j]
  · exact iff_of_false (fun h => lt h.1) (fun h => lt h.1)

def Size {α : Type} (P : α → Prop) (k : Nat) :=
  ∃ f : Fin k → α, (∀ i, P (f i)) ∧ (∀ i j, f i = f j → i = j) ∧
    ∀ x, P x → ∃ i, f i = x

theorem size_map {α : Type} {P Q : α → Prop} {k : Nat} (f r : α → α)
    (left : ∀ x, r (f x) = x) (right : ∀ x, f (r x) = x)
    (pred : ∀ x, P x ↔ Q (f x)) (sz : Size P k) : Size Q k := by
  obtain ⟨l,ok,one,all⟩ := sz
  refine ⟨fun i => f (l i),fun i => (pred _).mp (ok i),?_,?_⟩
  · intro i j eq
    exact one i j ((left _).symm.trans ((congrArg r eq).trans (left _)))
  · intro x hx
    obtain ⟨i,hi⟩ := all (r x) ((pred _).mpr ((right x).symm ▸ hx))
    exact ⟨i,(congrArg f hi).trans (right x)⟩

theorem size_iff {α : Type} {P Q : α → Prop} {k : Nat} (f r : α → α)
    (left : ∀ x, r (f x) = x) (right : ∀ x, f (r x) = x)
    (pred : ∀ x, P x ↔ Q (f x)) : Size P k ↔ Size Q k := by
  refine ⟨size_map f r left right pred, size_map r f right left ?_⟩
  intro y
  rw [pred,right]

theorem redo (g : Frame) (X : Trace) : rename g (rename (reverseFrame g) X) = X := by
  funext t i
  change X t ((g t).f ((g t).b i)) = X t i
  rw [(g t).right]

def PossibleCost (H : History) (n : Nat) (D : Subset) (k : Nat) :=
  ∃ X, Fits H n D X ∧ Size (Charged H n X) k

theorem intrinsic (emb : Maps H J n p) (D : Subset) (k : Nat) :
    (Size (Fits H n D) k ↔ Size (Fits J n (pushed p D)) k) ∧
    (PossibleCost H n D k ↔ PossibleCost J n (pushed p D) k) := by
  obtain ⟨g,rel,_,hp⟩ := frame_of_maps emb
  subst p
  have costs (X : Trace) : Size (Charged H n X) k ↔ Size (Charged J n (rename g X)) k := by
    refine size_iff (transport g) (transport (reverseFrame g)) ?_ ?_ (charged_iff rel)
    · rintro ⟨t,i,j,a⟩
      simp only [transport, reverseFrame, Perm.inv, Perm.left]
    · rintro ⟨t,i,j,a⟩
      simp only [transport, reverseFrame, Perm.inv, Perm.right]
  refine ⟨size_iff (rename g) (rename (reverseFrame g)) (undo g) (redo g)
    (fun _ => fits_iff rel), ?_⟩
  constructor
  · rintro ⟨X,ok,sz⟩
    exact ⟨rename g X, fits_forward rel ok, (costs X).mp sz⟩
  · rintro ⟨Y,ok,sz⟩
    let X := rename (reverseFrame g) Y
    have eq : rename g X = Y := redo g Y
    exact ⟨X, (fits_iff rel).mpr (eq.symm ▸ ok), (costs X).mpr (eq.symm ▸ sz)⟩

#print axioms frame_of_maps
#print axioms fits_iff
#print axioms charged_iff
#print axioms intrinsic

/-! ## Transport of actual couples

The matching x t gives each man's wife at the end of layer t. An output
group fixes its men's partners if idle and rotates them by one cycle if
marked. Relabelling the groups leaves x entirely unchanged. In particular
any initial identity, bijectivity and no-return conditions on x persist.
-/
abbrev Man := Fin 9
abbrev Assignment := Nat → Man → Man
abbrev Groups := Nat → Man → Slot

def succCycle {k : Nat} (a : Fin k) : Fin k :=
  if h : a.val+1 < k then ⟨a.val+1,h⟩ else ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩

def action (x : Assignment) (t : Nat) (mark : Prop) (uses : Man → Prop) :=
  (¬ mark → ∀ m, uses m → x (t+1) m = x t m) ∧
  (mark → ∃ k, 2 ≤ k ∧ k ≤ 9 ∧ ∃ a : Fin k → Man,
    (∀ i j, a i = a j → i = j) ∧ (∀ m, uses m ↔ ∃ i, a i = m) ∧
    ∀ i, x (t+1) (a i) = x t (a (succCycle i)))

def Routed (H : History) (n : Nat) (x : Assignment) (R : Groups) :=
  (∀ m, R 0 m = 0) ∧ ∀ t, t < n →
   (∀ i j, Size (fun m => R t m = i ∧ R (t+1) m = j) ((H t).count i j)) ∧
   (∀ j, action x t ((H t).marked j) (fun m => R (t+1) m = j))

private theorem to_old (q : Perm) (i j : Slot) : q.f i = j ↔ i = q.b j :=
  ⟨fun eq => (q.left i).symm.trans (congrArg q.b eq),
   fun eq => (congrArg q.f eq).trans (q.right j)⟩

variable {x : Assignment} {R : Groups}

theorem same_partners (emb : Maps H J n p) (route : Routed H n x R) :
    ∃ U, Routed J n x U ∧ ∀ m, U n m = p.f (R n m) := by
  obtain ⟨g,rel,zero,last⟩ := frame_of_maps emb
  let U : Groups := fun t m => (g t).f (R t m)
  have slot (t m j) : U t m = j ↔ R t m = (g t).b j := to_old _ _ _
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · intro m
    change (g 0).f (R 0 m) = 0
    rw [zero]
    exact route.1 m
  · intro t ht
    have back := (rel t ht).symm
    constructor
    · intro i j
      have eq : (H t).count ((g t).b i) ((g (t+1)).b j) = (J t).count i j :=
        back.cells i j
      have seteq : (fun m => U t m = i ∧ U (t+1) m = j) =
          (fun m => R t m = (g t).b i ∧ R (t+1) m = (g (t+1)).b j) := by
        funext m
        exact propext (and_congr (slot _ _ _) (slot _ _ _))
      rw [← eq, seteq]
      exact (route.2 t ht).1 _ _
    · intro j
      have eq : (H t).marked ((g (t+1)).b j) = (J t).marked j := propext (back.mark j)
      have seteq : (fun m => U (t+1) m = j) = (fun m => R (t+1) m = (g (t+1)).b j) :=
        funext fun m => propext (slot _ _ _)
      rw [← eq, seteq]
      exact (route.2 t ht).2 _
  · intro m
    change (g n).f (R n m) = _
    rw [last]

/-- Coverage with the actual matching trajectory and all intrinsic
    numerical queries. The independent input requirements are ancestry of
    tested permutations and availability before orbit pruning. -/
theorem routed_coverage (K : Key) {S : Store} (anc : Ancestry S)
    (ok : Available W d raw) (route : Routed W d x R) :
    ∃ H p U, raw d H ∧ Maps W H d p ∧ Passes K S d H ∧ Routed H d x U ∧
      (∀ m, U d m = p.f (R d m)) ∧
      ∀ D k, (Size (Fits W d D) k ↔ Size (Fits H d (pushed p D)) k) ∧
        (PossibleCost W d D k ↔ PossibleCost H d (pushed p D) k) := by
  obtain ⟨H,p,avail,emb,passes⟩ := coverage K anc ok
  obtain ⟨U,route',endpoints⟩ := same_partners emb route
  exact ⟨H,p,U,avail,emb,passes,route',endpoints,intrinsic emb⟩

#print axioms same_partners
#print axioms routed_coverage

end OrbitCoverage
