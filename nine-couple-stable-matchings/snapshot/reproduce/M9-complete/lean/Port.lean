import Std

/-!
Normalized port routing for the stable marriage walk search.

A gate is a partner permutation p and an arbitrary ordering q of the output men.
Both maps act on all ports and are the identity off the gate.  At output i the
incoming man is from q i and the incoming woman is from p (q i).

Theorems here concern abstract relations, for any port type (in particular
Fin 9).  They do not assume any numerical bound or certify a C++ execution,
bit packing, or enumeration of the graph.  AI-assisted proof by OpenAI Codex.
-/

namespace Port

universe u

/-- Permutations as maps with explicit two-sided inverses. -/
structure Perm (α : Type u) where
  f : α → α
  b : α → α
  left : ∀ i, b (f i) = i
  right : ∀ i, f (b i) = i

variable {α : Type u}

instance : CoeFun (Perm α) (fun _ => α → α) := ⟨Perm.f⟩

namespace Perm

def ident : Perm α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def inv (p : Perm α) : Perm α := ⟨p.b, p.f, p.right, p.left⟩
def comp (p q : Perm α) : Perm α :=
  ⟨fun i => p (q i), fun i => q.b (p.b i),
    fun i => by rw [p.left, q.left], fun i => by rw [q.right, p.right]⟩

@[simp] theorem id_app (i : α) : ident i = i := rfl
@[simp] theorem comp_app (p q : Perm α) (i : α) : p.comp q i = p (q i) := rfl
@[simp] theorem inv_app (p : Perm α) (i : α) : p.inv (p i) = i := p.left i
@[simp] theorem app_inv (p : Perm α) (i : α) : p (p.inv i) = i := p.right i

theorem inj (p : Perm α) : Function.Injective p.f := by
  intro i j h
  exact (p.left i).symm.trans ((congrArg p.b h).trans (p.left j))

theorem inv_fixed (p : Perm α) (i : α) : p.inv i = i ↔ p i = i := by
  constructor
  · intro h
    exact (congrArg p.f h.symm).trans (p.app_inv i)
  · intro h
    exact (congrArg p.inv.f h.symm).trans (p.inv_app i)

end Perm

structure Gate (α : Type u) where
  p : Perm α
  q : Perm α

/-- Directed reachability along p. -/
inductive Path (p : Perm α) : α → α → Prop
  | refl (i) : Path p i i
  | step (i) : Path p i (p i)
  | trans {i j k} : Path p i j → Path p j k → Path p i k

/-- The moved ports are exactly S and belong to one cycle. -/
structure Allowed (S : α → Prop) (g : Gate α) : Prop where
  nonempty : ∃ i, S i
  support : ∀ i, S i ↔ g.p i ≠ i
  one : ∀ i j, S i → S j → Path g.p i j
  outputs : ∀ i, ¬S i → g.q i = i

abbrev Mat (α : Type u) := α → α → Prop

/-- Relations for labelled men and women. Each side has one label per port. -/
structure History (α : Type u) where
  m : Perm α
  w : Perm α
  met : Mat α

def Current (h : History α) := ∀ i, h.met (h.m i) (h.w i)
def start : History α := ⟨.ident, .ident, Eq⟩
def norm (h : History α) : Mat α := fun i j => i ≠ j ∧ h.met (h.m i) (h.w j)
def clear (B : Mat α) := ∀ i, ¬B i i

/-- An actual change of woman must lead to a previously unencountered pair. -/
def NewPartners (h : History α) (g : Gate α) :=
  ∀ i, h.w (g.p i) ≠ h.w i → ¬h.met (h.m i) (h.w (g.p i))

/-- Add the actual new couples and place them on the output ports. -/
def record (h : History α) (g : Gate α) : History α :=
  ⟨h.m.comp g.q, h.w.comp (g.p.comp g.q),
   fun m w => h.met m w ∨ ∃ i, h.m i = m ∧ h.w (g.p i) = w⟩

/-- Test requested off-diagonal cells on the incoming boundary. -/
def legal (B : Mat α) (g : Gate α) :=
  ∀ i, g.p i ≠ i → ¬B i (g.p i)

/-- Restore the diagonal, permute the rows and columns, remove the diagonal. -/
def update (B : Mat α) (g : Gate α) : Mat α :=
  fun i j => i ≠ j ∧ (g.q i = g.p (g.q j) ∨ B (g.q i) (g.p (g.q j)))

theorem current_start : Current (start (α := α)) := fun _ => rfl
theorem norm_start : norm (start (α := α)) = (fun _ _ => False) := by
  funext i j
  exact propext ⟨fun h => h.1 h.2, False.elim⟩

theorem current_record (h : History α) (g : Gate α) : Current (record h g) :=
  fun i => Or.inr ⟨g.q i, rfl, rfl⟩

theorem clear_norm (h : History α) : clear (norm h) := fun _ h => h.1 rfl
theorem clear_update (B : Mat α) (g : Gate α) : clear (update B g) := fun _ h => h.1 rfl

theorem no_repeat_iff (h : History α) (g : Gate α) :
    NewPartners h g ↔ legal (norm h) g := by
  constructor
  · intro hn i hi edge
    exact hn i (fun e => hi (h.w.inj e)) edge.2
  · intro hl i hi edge
    exact hl i (fun e => hi (congrArg h.w.f e))
      ⟨fun e => hi (congrArg h.w.f e.symm), edge⟩

/-- Exact transfer, even as an equation without assuming legality of the step. -/
theorem norm_record (h : History α) (hc : Current h) (g : Gate α) :
    norm (record h g) = update (norm h) g := by
  funext i j
  apply propext
  change (i ≠ j ∧ (h.met (h.m (g.q i)) (h.w (g.p (g.q j))) ∨
      ∃ t, h.m t = h.m (g.q i) ∧ h.w (g.p t) = h.w (g.p (g.q j)))) ↔ _
  constructor
  · rintro ⟨ne, old | ⟨t, hm, hw⟩⟩
    · by_cases he : g.q i = g.p (g.q j)
      · exact ⟨ne, Or.inl he⟩
      · exact ⟨ne, Or.inr ⟨he, old⟩⟩
    · exact (ne (g.q.inj ((h.m.inj hm).symm.trans (g.p.inj (h.w.inj hw))))).elim
  · rintro ⟨ne, he | ⟨_, old⟩⟩
    · exact ⟨ne, Or.inl (by rw [he]; exact hc _)⟩
    · exact ⟨ne, Or.inl old⟩

abbrev Plan (α : Type u) := List (α → Prop)

/-- A fixed future wiring supplies the ordered participant sets of its gates. -/
def physical (h : History α) : Plan α → Prop
  | [] => True
  | S :: tail => ∃ g, Allowed S g ∧ NewPartners h g ∧ physical (record h g) tail

def success (B : Mat α) : Plan α → Prop
  | [] => True
  | S :: tail => ∃ g, Allowed S g ∧ legal B g ∧ success (update B g) tail

theorem physical_iff (h : History α) (hc : Current h) (L : Plan α) :
    physical h L ↔ success (norm h) L := by
  induction L generalizing h with
  | nil => exact Iff.rfl
  | cons S L ih =>
    simp only [physical, success, no_repeat_iff, ih _ (current_record _ _), norm_record h hc]

theorem from_empty (L : Plan α) : physical start L ↔ success (fun _ _ => False) L := by
  rw [physical_iff _ current_start, norm_start]

/-! ## Reversing the two sides -/

def mirror (B : Mat α) : Mat α := fun i j => B j i
def Gate.flip (g : Gate α) : Gate α := ⟨g.p.inv, g.p.comp g.q⟩

theorem Path.reverse {p : Perm α} {i j : α} (h : Path p i j) : Path p.inv j i := by
  induction h with
  | refl i => exact .refl i
  | step i => simpa only [Perm.inv_app] using Path.step (p := p.inv) (p i)
  | trans _ _ ih ij => exact .trans ij ih

theorem Allowed.flip {S : α → Prop} {g : Gate α} (ha : Allowed S g) : Allowed S g.flip := by
  refine ⟨ha.nonempty, fun i => ?_, fun i j hi hj => (ha.one j i hj hi).reverse, ?_⟩
  · exact (ha.support i).trans (not_congr (g.p.inv_fixed i)).symm
  · intro i hi
    have hp : g.p i = i := Classical.byContradiction (fun h => hi ((ha.support i).mpr h))
    exact (congrArg g.p.f (ha.outputs i hi)).trans hp

theorem legal_flip {B : Mat α} {g : Gate α} (hl : legal B g) :
    legal (mirror B) g.flip := by
  intro i hi edge
  change B (g.p.inv i) i at edge
  apply hl (g.p.inv i)
  · rw [Perm.app_inv]
    exact Ne.symm hi
  · rwa [Perm.app_inv]

theorem update_flip (B : Mat α) (g : Gate α) :
    update (mirror B) g.flip = mirror (update B g) := by
  funext i j
  simp only [mirror, update, Gate.flip, Perm.comp_app, Perm.inv_app]
  exact propext (and_congr ne_comm (or_congr eq_comm Iff.rfl))

theorem mirror_success {B : Mat α} {L : Plan α} (h : success B L) :
    success (mirror B) L := by
  induction L generalizing B with
  | nil => trivial
  | cons S L ih =>
    obtain ⟨g, ha, hl, rest⟩ := h
    refine ⟨g.flip, ha.flip, legal_flip hl, ?_⟩
    rw [update_flip]
    exact ih rest

/-- No change to the future wiring. Canonicalizing by transpose at any boundary
preserves feasibility of the whole suffix, in both directions. -/
theorem success_mirror_iff (B : Mat α) (L : Plan α) :
    success (mirror B) L ↔ success B L := ⟨fun h => mirror_success h, mirror_success⟩

/-! ## Disjoint gates

These lemmas allow arbitrary disjoint cycles, including swaps.  An idle port is
fixed by both input maps, so its row and column labels do not change.
-/

def Idle (g : Gate α) (i : α) := g.p i = i ∧ g.q i = i
def Apart (g h : Gate α) := ∀ i, Idle g i ∨ Idle h i

theorem Allowed.apart {S T : α → Prop} {g h : Gate α}
    (hg : Allowed S g) (hh : Allowed T h) (disj : ∀ i, S i → ¬T i) : Apart g h := by
  have idle {A : α → Prop} {k : Gate α} (ha : Allowed A k) (i : α) (hi : ¬A i) :
      Idle k i :=
    ⟨Classical.byContradiction (fun neq => hi ((ha.support i).mpr neq)), ha.outputs i hi⟩
  intro i
  by_cases hi : S i
  · exact Or.inr (idle hh i (disj i hi))
  · exact Or.inl (idle hg i hi)

theorem unchanged {g : Gate α} {i j : α} (hi : Idle g i) (hj : Idle g j)
    (ne : i ≠ j) (B : Mat α) : update B g i j ↔ B i j := by
  simp [update, hi.2, hj.2, hj.1, ne]

theorem legal_unchanged (B : Mat α) {g h : Gate α} (disj : Apart g h) :
    legal (update B g) h ↔ legal B h := by
  have eq (i : α) (hi : h.p i ≠ i) : update B g i (h.p i) ↔ B i (h.p i) := by
    have left := (disj i).resolve_right (fun hidle => hi hidle.1)
    have right := (disj (h.p i)).resolve_right (fun hidle => hi (h.p.inj hidle.1))
    exact unchanged left right (Ne.symm hi) B
  exact ⟨fun hl i hi cell => hl i hi ((eq i hi).mpr cell),
         fun hl i hi cell => hl i hi ((eq i hi).mp cell)⟩

/-- The sequential test uses each actual current matrix. -/
def serial (B : Mat α) : List (Gate α) → Prop
  | [] => True
  | g :: gs => legal B g ∧ serial (update B g) gs

/-- All requested off-diagonal cells may be tested on the *incoming* B. -/
theorem precheck (B : Mat α) (gs : List (Gate α)) (pw : gs.Pairwise Apart) :
    serial B gs ↔ ∀ g ∈ gs, legal B g := by
  induction gs generalizing B with
  | nil => simp [serial]
  | cons g gs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp pw
    rw [serial, ih _ htail]
    constructor
    · rintro ⟨head, tail⟩ k hk
      rcases List.mem_cons.mp hk with e | mem
      · exact e.symm ▸ head
      · exact (legal_unchanged B (hhead k mem)).mp (tail k mem)
    · intro hl
      exact ⟨hl g (by simp), fun k hk =>
        (legal_unchanged B (hhead k hk)).mpr (hl k (List.mem_cons_of_mem _ hk))⟩

/-- Pure row and column permutation without any diagonal operations. -/
def pull (B : Mat α) (g : Gate α) : Mat α := fun i j => B (g.q i) (g.p (g.q j))

/-- Where the old diagonal goes, restricted to off-diagonal cells. -/
def marks (g : Gate α) : Mat α := fun i j => i ≠ j ∧ g.q i = g.p (g.q j)

def join (A B : Mat α) : Mat α := fun i j => A i j ∨ B i j

theorem split_update {B : Mat α} {g : Gate α} (hc : clear B) (hl : legal B g) :
    update B g = join (pull B g) (marks g) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨ne, diag | old⟩
    · exact Or.inr ⟨ne, diag⟩
    · exact Or.inl old
  · rintro (old | ⟨ne, diag⟩)
    · refine ⟨?_, Or.inr old⟩
      intro e
      subst j
      change B (g.q i) (g.p (g.q i)) at old
      by_cases h : g.p (g.q i) = g.q i
      · rw [h] at old
        exact hc _ old
      · exact hl _ h old
    · exact ⟨ne, Or.inl diag⟩

theorem marks_moved {g : Gate α} {i j : α} (h : marks g i j) :
    ¬Idle g i ∧ ¬Idle g j := by
  constructor
  · intro hi
    have fix : g.p (g.q i) = g.q i := by rw [hi.2, hi.1]
    exact h.1 (g.q.inj (g.p.inj (fix.trans h.2)))
  · intro hj
    have fix : g.p (g.q j) = g.q j := by rw [hj.2, hj.1]
    exact h.1 (g.q.inj (h.2.trans fix))

theorem pull_marks {g h : Gate α} (disj : Apart g h) : pull (marks g) h = marks g := by
  have endpoints {i j : α} (e : marks g i j) : h.q i = i ∧ h.p (h.q j) = j := by
    have hi := (disj i).resolve_left (marks_moved e).1
    have hj := (disj j).resolve_left (marks_moved e).2
    exact ⟨hi.2, by rw [hj.2, hj.1]⟩
  funext i j
  apply propext
  change marks g (h.q i) (h.p (h.q j)) ↔ marks g i j
  constructor
  · intro e
    obtain ⟨fi, fj⟩ := endpoints e
    have ei := h.q.inj fi
    have ej : h.p (h.q j) = j := h.q.inj (h.p.inj fj)
    rwa [ei, ej] at e
  · intro e
    obtain ⟨fi, fj⟩ := endpoints e
    rwa [fi, fj]

theorem carry_marks (B : Mat α) (g : Gate α) (gs : List (Gate α))
    (disj : ∀ k ∈ gs, Apart g k) :
    gs.foldl pull (join B (marks g)) = join (gs.foldl pull B) (marks g) := by
  induction gs generalizing B with
  | nil => rfl
  | cons h gs ih =>
    have fix : pull (join B (marks g)) h = join (pull B h) (marks g) := by
      change join (pull B h) (pull (marks g) h) = _
      rw [pull_marks (disj h (by simp))]
    rw [List.foldl_cons, List.foldl_cons, fix, ih _ (fun k mem => disj k (List.mem_cons_of_mem _ mem))]

def combined (gs : List (Gate α)) : Mat α := fun i j => ∃ g ∈ gs, marks g i j

/-- Deferred mask insertion.  On disjoint legal gates it suffices to move rows
and columns first, then OR in all off-diagonal old couples in one operation. -/
theorem defer_marks (B : Mat α) (gs : List (Gate α)) (hc : clear B)
    (pw : gs.Pairwise Apart) (hl : ∀ g ∈ gs, legal B g) :
    gs.foldl update B = join (gs.foldl pull B) (combined gs) := by
  induction gs generalizing B with
  | nil =>
    funext i j
    simp [join, combined]
  | cons g gs ih =>
    have ser := (precheck B _ pw).mpr hl
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp pw
    rw [serial] at ser
    rw [List.foldl_cons, ih _ (clear_update B g) htail ((precheck _ _ htail).mp ser.2),
      split_update hc ser.1, carry_marks _ _ _ hhead, List.foldl_cons]
    funext i j
    simp only [join, combined, List.mem_cons]
    apply propext
    constructor
    · rintro ((a | b) | ⟨k, hk, mk⟩)
      · exact Or.inl a
      · exact Or.inr ⟨g, Or.inl rfl, b⟩
      · exact Or.inr ⟨k, Or.inr hk, mk⟩
    · rintro (a | ⟨k, e | hk, mk⟩)
      · exact Or.inl (Or.inl a)
      · subst k; exact Or.inl (Or.inr mk)
      · exact Or.inr ⟨k, hk, mk⟩

/-! ## Specialization to two-port gates -/

def two (a b : α) : α → Prop := fun i => i = a ∨ i = b
def cross (a b : α) : Mat α := fun i j => (i = a ∧ j = b) ∨ (i = b ∧ j = a)

variable {a b : α} {g : Gate α}

private theorem stays_two (r : Perm α) (fixed : ∀ i, ¬two a b i → r i = i)
    {x : α} (hx : two a b x) : two a b (r x) := by
  apply Classical.byContradiction
  intro he
  exact he ((r.inj (fixed (r x) he)).symm ▸ hx)

theorem swap_p (_ab : a ≠ b) (ha : Allowed (two a b) g) :
    g.p a = b ∧ g.p b = a ∧ ∀ i, ¬two a b i → g.p i = i := by
  have fixed (i) (h : ¬two a b i) : g.p i = i :=
    Classical.byContradiction (fun ne => h ((ha.support i).mpr ne))
  have aa : two a b a := Or.inl rfl
  have bb : two a b b := Or.inr rfl
  have pa := stays_two g.p fixed aa
  have pb := stays_two g.p fixed bb
  exact ⟨pa.resolve_left ((ha.support a).mp aa),
      pb.resolve_right ((ha.support b).mp bb), fixed⟩

theorem swap_invol (ab : a ≠ b) (ha : Allowed (two a b) g) (i : α) :
    g.p (g.p i) = i := by
  obtain ⟨pa, pb, fix⟩ := swap_p ab ha
  by_cases hi : two a b i
  · rcases hi with e | e <;> subst i <;> simp only [pa, pb]
  · rw [fix i hi, fix i hi]

theorem swap_q (ab : a ≠ b) (ha : Allowed (two a b) g) :
    (∀ i, g.q i = i) ∨ (∀ i, g.q i = g.p i) := by
  obtain ⟨pa, pb, fix⟩ := swap_p ab ha
  have qa := stays_two g.q ha.outputs (x := a) (Or.inl rfl)
  have qb := stays_two g.q ha.outputs (x := b) (Or.inr rfl)
  rcases qa with e | e
  · have r := qb.resolve_left (fun f => ab (g.q.inj (e.trans f.symm)))
    left
    intro i
    by_cases hi : two a b i
    · rcases hi with hi | hi <;> subst i <;> assumption
    · exact ha.outputs i hi
  · have r := qb.resolve_right (fun f => ab (g.q.inj (e.trans f.symm)))
    right
    intro i
    by_cases hi : two a b i
    · rcases hi with hi | hi <;> subst i
      · exact e.trans pa.symm
      · exact r.trans pb.symm
    · exact (ha.outputs i hi).trans (fix i hi).symm

theorem swap_legal (B : Mat α) (ab : a ≠ b) (ha : Allowed (two a b) g) :
    legal B g ↔ ¬B a b ∧ ¬B b a := by
  obtain ⟨pa, pb, _⟩ := swap_p ab ha
  constructor
  · intro hl
    exact ⟨pa ▸ hl a ((ha.support a).mp (Or.inl rfl)),
           pb ▸ hl b ((ha.support b).mp (Or.inr rfl))⟩
  · rintro ⟨left, right⟩ i hi
    rcases (ha.support i).mpr hi with e | e <;> subst i
    · rwa [pa]
    · rwa [pb]

theorem swap_marks (ab : a ≠ b) (ha : Allowed (two a b) g) :
    marks g = cross a b := by
  obtain ⟨pa, pb, fix⟩ := swap_p ab ha
  have on {i : α} (hi : ¬Idle g i) : two a b i :=
    Classical.byContradiction (fun off => hi ⟨fix i off, ha.outputs i off⟩)
  funext i j
  apply propext
  constructor
  · intro m
    obtain ⟨mi, mj⟩ := marks_moved m
    rcases on mi with e | e <;> rcases on mj with f | f <;> subst i <;> subst j
    · exact (m.1 rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (m.1 rfl).elim
  · rintro (⟨e,f⟩ | ⟨e,f⟩) <;> subst i <;> subst j
    · refine ⟨ab, ?_⟩
      rcases swap_q ab ha with q | q
      · rw [q, q, pb]
      · rw [q, q, swap_invol ab ha, pa]
    · refine ⟨Ne.symm ab, ?_⟩
      rcases swap_q ab ha with q | q
      · rw [q, q, pa]
      · rw [q, q, swap_invol ab ha, pb]

def rowSwap (B : Mat α) (p : Perm α) : Mat α := fun i j => B (p i) j
def colSwap (B : Mat α) (p : Perm α) : Mat α := fun i j => B i (p j)

theorem swap_pull (B : Mat α) (ab : a ≠ b) (ha : Allowed (two a b) g) :
    pull B g = rowSwap B g.p ∨ pull B g = colSwap B g.p := by
  rcases swap_q ab ha with q | q
  · right
    funext i j
    simp only [pull, colSwap, q]
  · left
    funext i j
    simp only [pull, rowSwap, q, swap_invol ab ha]

theorem swap_update {B : Mat α} (hc : clear B) (hl : legal B g)
    (ab : a ≠ b) (ha : Allowed (two a b) g) :
    update B g = join (rowSwap B g.p) (cross a b) ∨
    update B g = join (colSwap B g.p) (cross a b) := by
  rw [split_update hc hl, swap_marks ab ha]
  exact (swap_pull B ab ha).imp (fun e => by rw [e]) (fun e => by rw [e])

theorem cross_symm (a b : α) : mirror (cross a b) = cross a b := by
  funext i j
  apply propext
  exact ⟨fun h => h.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm),
         fun h => h.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)⟩

/-- A deferred mask from any prefix of swaps is symmetric. -/
theorem combined_symm (gs : List (Gate α))
    (swaps : ∀ k ∈ gs, ∃ u v, u ≠ v ∧ Allowed (two u v) k) :
    mirror (combined gs) = combined gs := by
  have sym (i j : α) (h : combined gs i j) : combined gs j i := by
    obtain ⟨k, hk, mk⟩ := h
    obtain ⟨u, v, ne, allowed⟩ := swaps k hk
    refine ⟨k, hk, ?_⟩
    rw [swap_marks ne allowed] at mk ⊢
    change mirror (cross u v) i j
    rwa [cross_symm]
  funext i j
  exact propext ⟨sym j i, sym i j⟩

/-- It is safe to skip the second placement at a symmetric raw matrix, even
when a symmetric insertion mask M from earlier swaps is still deferred.
Here B is the raw matrix, and join B M is the true incoming matrix. -/
theorem skip_second {B M : Mat α} (sym : mirror B = B) (masks : mirror M = M)
    (p : Perm α) (a b : α) (L : Plan α) :
    success (join (rowSwap (join B M) p) (cross a b)) L ↔
    success (join (colSwap (join B M) p) (cross a b)) L := by
  have incoming : mirror (join B M) = join B M := by
    change join (mirror B) (mirror M) = _
    rw [sym, masks]
  rw [← success_mirror_iff (join (rowSwap _ _) _) L]
  change success (join (colSwap (mirror (join B M)) p) (mirror (cross a b))) L ↔ _
  rw [incoming, cross_symm]

/-! ## Fresh input couples

A permutation supported on fresh input ports relabels these isolates without
changing B.  Conjugate the partner cycle, but only postcompose the output map.
-/

def Fresh (B : Mat α) (i : α) := ∀ j, ¬B i j ∧ ¬B j i

def Supported (r : Perm α) (F : α → Prop) := ∀ i, ¬F i → r i = i

theorem Supported.maps {r : Perm α} {F : α → Prop} (hr : Supported r F) (i : α) :
    F (r i) ↔ F i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hi
    rw [hr i hi] at h
    exact hi h
  · intro hi
    apply Classical.byContradiction
    intro h
    exact h ((r.inj (hr (r i) h)).symm ▸ hi)

theorem fresh_eq {B : Mat α} {r : Perm α} (hr : Supported r (Fresh B)) (i j : α) :
    B (r i) (r j) ↔ B i j := by
  by_cases hi : Fresh B i
  · exact iff_of_false (((hr.maps i).mpr hi) (r j)).1 (hi j).1
  by_cases hj : Fresh B j
  · exact iff_of_false (((hr.maps j).mpr hj) (r i)).2 (hj i).2
  rw [hr i hi, hr j hj]

def Gate.rename (g : Gate α) (r : Perm α) : Gate α :=
  ⟨r.comp (g.p.comp r.inv), r.comp g.q⟩

theorem rename_p (g : Gate α) (r : Perm α) (i : α) :
    (g.rename r).p (r i) = r (g.p i) := by
  simp only [Gate.rename, Perm.comp_app, Perm.inv_app]

theorem Path.rename {g : Gate α} {i j : α} (h : Path g.p i j) (r : Perm α) :
    Path (g.rename r).p (r i) (r j) := by
  induction h with
  | refl i => exact .refl _
  | step i => rw [← rename_p]; exact .step _
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem Allowed.rename {S : α → Prop} {r : Perm α} (ha : Allowed S g)
    (hr : Supported r S) : Allowed S (g.rename r) := by
  refine ⟨ha.nonempty, ?_, ?_, ?_⟩
  · intro i
    have at_image (j : α) : S (r j) ↔ (g.rename r).p (r j) ≠ r j := by
      rw [hr.maps, ha.support, rename_p]
      exact ⟨fun h e => h (r.inj e), fun h e => h (congrArg r.f e)⟩
    simpa only [Perm.app_inv] using at_image (r.inv i)
  · intro i j hi hj
    have pre (x) (hx : S x) : S (r.inv x) := by
      apply (hr.maps _).mp
      rwa [Perm.app_inv]
    simpa only [Perm.app_inv] using
      (ha.one _ _ (pre i hi) (pre j hj)).rename (g := g) r
  · intro i hi
    exact (congrArg r.f (ha.outputs i hi)).trans (hr i hi)

theorem fresh_rename {r : Perm α} {B : Mat α} (hr : Supported r (Fresh B))
    (hl : legal B g) :
    legal B (g.rename r) ∧ update B (g.rename r) = update B g := by
  constructor
  · intro i
    have at_image (j : α) : (g.rename r).p (r j) ≠ r j →
        ¬ B (r j) ((g.rename r).p (r j)) := by
      rw [rename_p, fresh_eq hr]
      exact fun h => hl _ (fun e => h (congrArg r.f e))
    simpa only [Perm.app_inv] using at_image (r.inv i)
  · funext i j
    apply propext
    change (i ≠ j ∧ (r (g.q i) = (g.rename r).p (r (g.q j)) ∨
      B (r (g.q i)) ((g.rename r).p (r (g.q j))))) ↔ _
    rw [rename_p, fresh_eq hr]
    exact and_congr Iff.rfl (or_congr ⟨fun e => r.inj e, congrArg r.f⟩ Iff.rfl)


/- A finite lexicographic minimum supplies an increasing representative,
without assuming any particular sorting or permutation-enumeration routine. -/

private theorem minimize {β : Type u} (P : β → Prop) (f : β → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have go (m : Nat) (x : β) (hx : P x) (e : f x = m) :
      ∃ z, P z ∧ ∀ y, P y → f z ≤ f y := by
    induction m using Nat.strongRecOn generalizing x with
    | ind m ih =>
      by_cases best : ∀ y, P y → f x ≤ f y
      · exact ⟨x, hx, best⟩
      · apply Classical.byContradiction
        intro bad
        apply best
        intro y hy
        exact Nat.le_of_not_lt (fun lt => bad (ih (f y) (e ▸ lt) y hy rfl))
  obtain ⟨x, hx⟩ := h
  exact go _ x hx rfl

private theorem lex_min {β : Type u} {n : Nat} (P : β → Prop) (f : β → Fin n → Nat)
    (h : ∃ x, P x) (k : Nat) (hk : k ≤ n) :
    ∃ x, P x ∧ ∀ i : Fin n, i.val < k → ∀ y, P y →
      (∀ j : Fin n, j.val < i.val → f y j = f x j) → f x i ≤ f y i := by
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨x, hx, minimal⟩ := ih (by omega)
    let ix : Fin n := ⟨k, hk⟩
    let Q (y : β) := P y ∧ ∀ j : Fin n, j.val < k → f y j = f x j
    obtain ⟨z, ⟨hz, agree⟩, hzmin⟩ :=
      minimize Q (fun y => f y ix) ⟨x, hx, fun _ _ => rfl⟩
    refine ⟨z, hz, ?_⟩
    intro i hi y hy before
    by_cases lt : i.val < k
    · rw [agree i lt]
      exact minimal i lt y hy (fun j hj => (before j hj).trans (agree j (Nat.lt_trans hj lt)))
    · have eq : i = ix := Fin.ext (by change i.val = k; omega)
      subst i
      exact hzmin _ ⟨hy, fun j hj => (before j hj).trans (agree j hj)⟩

open Classical in
private noncomputable def exchange (a b : α) : Perm α :=
  let f : α → α := fun i => if i = a then b else if i = b then a else i
  have inv (i) : f (f i) = i := by
    by_cases ia : i = a
    · by_cases ab : a = b
      · subst b; simp [f, ia]
      · simp [f, ia, Ne.symm ab]
    · by_cases ib : i = b
      · simp [f, ib, show b ≠ a by rwa [← ib]]
      · simp [f, ia, ib]
  ⟨f, f, inv, inv⟩

private theorem exchange_here (a b : α) : exchange a b a = b := by
  simp [exchange]

private theorem exchange_away {a b i : α} (ha : i ≠ a) (hb : i ≠ b) :
    exchange a b i = i := by simp [exchange, ha, hb]

/-- port lists the gate's ports in their local order. rank recovers the local
index on these ports.  Values of rank off the gate play no role. -/
def increasing {n : Nat} (port : Fin n → α) (rank : α → Nat) (B : Mat α)
    (g : Gate α) :=
  ∀ i j : Fin n, i.val < j.val → Fresh B (g.q (port i)) → Fresh B (g.q (port j)) →
    rank (g.q (port i)) < rank (g.q (port j))

theorem increasing_representative {S : α → Prop} {B : Mat α} {n : Nat}
    (port : Fin n → α) (rank : α → Nat) (index : ∀ i, rank (port i) = i.val)
    (cover : ∀ x, S x ↔ ∃ i, port i = x) (ha : Allowed S g) (hl : legal B g) :
    ∃ k, Allowed S k ∧ legal B k ∧ increasing port rank B k ∧
      update B k = update B g := by
  let F (x) := S x ∧ Fresh B x
  let P (r : Perm α) := Supported r F
  let score (r : Perm α) (i : Fin n) := rank (r (g.q (port i)))
  obtain ⟨r, hr, minimal⟩ := lex_min P score
    ⟨Perm.ident, fun _ _ => rfl⟩ n (Nat.le_refl _)
  have rs : Supported r S := fun x h => hr x (fun e => h e.1)
  have rf : Supported r (Fresh B) := fun x h => hr x (fun e => h e.2)
  let k := g.rename r
  have ak : Allowed S k := ha.rename rs
  have hk := fresh_rename rf hl
  refine ⟨k, ak, hk.1, ?_, hk.2⟩
  intro i j ij fi fj
  let atPort (i : Fin n) := k.q (port i)
  have same (t : Fin n) : S (atPort t) :=
    (Supported.maps (r := k.q) (F := S) ak.outputs _).mpr
      ((cover _).mpr ⟨t, rfl⟩)
  have uniq (s t : Fin n) (h : atPort s = atPort t) : s.val = t.val := by
    have e := congrArg rank (k.q.inj h)
    rwa [index, index] at e
  have rank_inj (s t : Fin n) (e : rank (atPort s) = rank (atPort t)) :
      s.val = t.val := by
    obtain ⟨u, eu⟩ := (cover _).mp (same s)
    obtain ⟨v, ev⟩ := (cover _).mp (same t)
    rw [← eu, ← ev, index, index] at e
    have uv := Fin.ext e
    exact uniq s t (eu.symm.trans ((congrArg port uv).trans ev))
  let y := (exchange (atPort i) (atPort j)).comp r
  have py : P y := by
    intro x hx
    have xi : x ≠ atPort i := by
      intro e
      exact hx (e ▸ show F (atPort i) from ⟨same i, fi⟩)
    have xj : x ≠ atPort j := by
      intro e
      exact hx (e ▸ show F (atPort j) from ⟨same j, fj⟩)
    exact (congrArg (exchange (atPort i) (atPort j)).f (hr x hx)).trans (exchange_away xi xj)
  have earlier (s : Fin n) (h : s.val < i.val) : score y s = score r s := by
    have si : atPort s ≠ atPort i := fun e => (Nat.ne_of_lt h) (uniq s i e)
    have sj : atPort s ≠ atPort j :=
      fun e => (Nat.ne_of_lt (Nat.lt_trans h ij)) (uniq s j e)
    exact congrArg rank (exchange_away si sj)
  have le := minimal i i.isLt y py earlier
  change rank (atPort i) ≤ rank (exchange (atPort i) (atPort j) (atPort i)) at le
  rw [exchange_here] at le
  exact Nat.lt_of_le_of_ne le (fun e => Nat.ne_of_lt ij (rank_inj _ _ e))

/-- Thus requiring increasing order at this gate loses no successful suffix.
This says nothing about omitting partner cycles, even for all-fresh inputs. -/
theorem success_increasing_iff {S : α → Prop} {n : Nat}
    (port : Fin n → α) (rank : α → Nat) (index : ∀ i, rank (port i) = i.val)
    (cover : ∀ x, S x ↔ ∃ i, port i = x) (B : Mat α) (L : Plan α) :
    success B (S :: L) ↔ ∃ g, Allowed S g ∧ legal B g ∧ increasing port rank B g ∧
      success (update B g) L := by
  constructor
  · rintro ⟨g, ha, hl, hs⟩
    obtain ⟨k, ak, lk, inc, eq⟩ :=
      increasing_representative port rank index cover ha hl
    exact ⟨k, ak, lk, inc, by rwa [eq]⟩
  · rintro ⟨g, ha, hl, _, hs⟩
    exact ⟨g, ha, hl, hs⟩

#print axioms norm_record
#print axioms no_repeat_iff
#print axioms physical_iff
#print axioms from_empty
#print axioms update_flip
#print axioms success_mirror_iff
#print axioms Allowed.apart
#print axioms precheck
#print axioms defer_marks
#print axioms swap_legal
#print axioms swap_update
#print axioms combined_symm
#print axioms skip_second
#print axioms fresh_rename
#print axioms increasing_representative
#print axioms success_increasing_iff

end Port
