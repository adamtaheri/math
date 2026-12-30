import Port

/-!
Prefix canonicalization for the order-nine search, corresponding to
M9-complete/src/orbits.hpp.  OpenAI Codex.

Use eight slots at each depth, padding the incidence matrix with zero rows
and columns. An unmarked column is either an idle remainder or padding.
Keeping the idle vertices explicitly makes the prefix a layered directed
multigraph. A permutation is required at *each* intermediate boundary,
including the source boundary. We do not assume that a fixed routing is
symmetric. Only the whole incidence graph is compared.

The main result 'covers' transports a history through the orbit cut,
including arbitrary destination order chosen by an emitting search.
Its hypotheses separate prefix admissibility, generation and storage.
This is a semantic proof, not verification of machine code or graph files.
-/

namespace Orbit

open Port

abbrev Slot := Fin 8
abbrev Relabel := Perm Slot

/-- Incidence from the previous boundary i to the new boundary j. -/
structure Layer where
  gate : Slot → Bool
  count : Slot → Slot → Nat
  small : ∀ i j, count i j < 16

abbrev Hist := List Layer  -- latest layer first

/-- Little-endian nibbles, indexed from the low end. -/
def pack : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + 16 * pack (fun i => f i.succ)

theorem pack_bound {n : Nat} (f : Fin n → Nat) (hf : ∀ i, f i < 16) :
    pack f < 16 ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    have b := ih (fun i => f i.succ) (fun i => hf _)
    have a := hf 0
    omega

theorem pack_inj {n : Nat} {f g : Fin n → Nat}
    (hf : ∀ i, f i < 16) (hg : ∀ i, g i < 16) (h : pack f = pack g) :
    ∀ i, f i = g i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack, pack] at h
    have b := hf 0
    have c := hg 0
    have same : f 0 = g 0 := by omega
    have rest : pack (fun i : Fin n => f i.succ) = pack (fun i : Fin n => g i.succ) := by
      omega
    intro i
    refine Fin.cases same ?_ i
    exact ih (fun j => hf _) (fun j => hg _) rest

def column (a : Layer) (j : Slot) : Nat := pack (fun i => a.count i j)

theorem column_bound (a : Layer) (j : Slot) : column a j < 4294967296 :=
  pack_bound (fun i => a.count i j) (fun i => a.small i j)

/-- Move old row i to row p i. Destination numbers are not moved yet. -/
def move (a : Layer) (p : Relabel) : Layer where
  gate := a.gate
  count i j := a.count (p.inv i) j
  small _ _ := a.small _ _

/-- An isomorphism of adjacent boundaries preserves every gate marker
and all edge multiplicities, including remainder columns. -/
structure Matches (a b : Layer) (p q : Relabel) : Prop where
  marks : ∀ j, b.gate (q j) = a.gate j
  edges : ∀ i j, b.count (p i) (q j) = a.count i j

variable {a b c : Layer} {p q r s : Relabel}

theorem Matches.refl (a : Layer) : Matches a a .ident .ident :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Matches.move (a : Layer) (p : Relabel) :
    Matches a (Orbit.move a p) p .ident :=
  ⟨fun _ => rfl, fun i j => by simp [Orbit.move]⟩

theorem Matches.trans (ab : Matches a b p q) (bc : Matches b c r s) :
    Matches a c (r.comp p) (s.comp q) :=
  ⟨fun j => (bc.marks _).trans (ab.marks j),
   fun i j => (bc.edges _ _).trans (ab.edges i j)⟩

theorem Matches.symm (ab : Matches a b p q) : Matches b a p.inv q.inv :=
  ⟨fun j => by simpa using (ab.marks (q.inv j)).symm,
   fun i j => by simpa using (ab.edges (p.inv i) (q.inv j)).symm⟩

theorem Matches.column (h : Matches a b p q) (j : Slot) :
    Orbit.column b (q j) = Orbit.column (Orbit.move a p) j := by
  unfold Orbit.column
  apply congrArg pack
  funext i
  simpa [Orbit.move] using h.edges (p.inv i) j

/-- This is the semantic test inside the rec loop in Sym::advance.
The split iteration range enforces equal marker bits. After used-mask
checking, q is a permutation of the active slots extended by the identity. -/
def Compared (a : Layer) (p q : Relabel) : Prop :=
  (∀ j, a.gate (q j) = a.gate j) ∧
  (∀ j, column a (q j) = column (move a p) j)

theorem compare_iff : Compared a p q ↔ Matches a a p q := by
  constructor
  · rintro ⟨marks, cols⟩
    refine ⟨marks, ?_⟩
    intro i j
    have eq := pack_inj (f := fun k => a.count k (q j))
      (g := fun k => (move a p).count k j)
      (fun k => a.small _ _) (fun k => (move a p).small _ _) (cols j) (p i)
    simpa [move] using eq
  · exact fun h => ⟨h.marks, h.column⟩

/-- The last parameter is the induced boundary map. The hidden intermediate
maps witness an actual layer-preserving multigraph isomorphism. -/
inductive Iso : Hist → Hist → Relabel → Prop where
  | root : Iso [] [] .ident
  | next {A B : Hist} {x y : Layer} {u v : Relabel} :
    Iso A B u → Matches x y u v → Iso (x :: A) (y :: B) v

variable {A B C : Hist}

theorem Iso.refl (A : Hist) : Iso A A .ident := by
  induction A with
  | nil => exact .root
  | cons _ _ ih => exact .next ih (.refl _)

theorem Iso.trans (ab : Iso A B p) (bc : Iso B C q) :
    Iso A C (q.comp p) := by
  induction ab generalizing C q with
  | root => cases bc; exact .root
  | next _ ab ih =>
    cases bc with
    | next rest bc => exact .next (ih rest) (ab.trans bc)

theorem Iso.symm (ab : Iso A B p) : Iso B A p.inv := by
  induction ab with
  | root => exact .root
  | next _ ab ih => exact .next ih ab.symm

/-- An overapproximation of all permutations ever returned, allowing
the identity shortcut and arbitrary suppression of candidates. -/
inductive Derived : Hist → Relabel → Prop where
  | identity (A : Hist) : Derived A .ident
  | advance {A : Hist} {a : Layer} {p q : Relabel} :
      Derived A p → Compared a p q → Derived (a :: A) q

theorem lift_boundary (h : Derived A p) : Iso A A p := by
  induction h with
  | identity => exact .refl _
  | advance _ check ih => exact .next ih (compare_iff.mp check)

theorem perm_slots (p : Relabel) :
    ((List.finRange 8).map p.f).Perm (List.finRange 8) := by
  have hn : ((List.finRange 8).map p.f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (p.inj e)) (List.nodup_finRange 8)
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange 8)).mpr
  intro i
  exact ⟨fun _ => List.mem_finRange _,
    fun _ => List.mem_map.mpr ⟨p.inv i, List.mem_finRange _, p.app_inv _⟩⟩

private def natLE (i j : Nat) : Bool := decide (i ≤ j)

private theorem sort_agrees {l m : List Nat} (e : l.Perm m) :
    l.mergeSort natLE = m.mergeSort natLE := by
  have h (xs : List Nat) : (xs.mergeSort natLE).Pairwise (· ≤ ·) := by
    have sorted := List.pairwise_mergeSort (le := natLE)
      (by simp [natLE]; omega) (by simp [natLE]; omega) xs
    simpa [natLE] using sorted
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (h l) (h m)
    ((List.mergeSort_perm _ _).trans (e.trans (List.mergeSort_perm _ _).symm))

def fields (a : Layer) : List Nat :=
  ((List.finRange 8).filter a.gate).map (column a)

def key (a : Layer) (i : Slot) : Nat :=
  ((fields a).mergeSort natLE).getD i.val 0

theorem Matches.fields (ab : Matches a b p q) :
    (Orbit.fields (Orbit.move a p)).Perm (Orbit.fields b) := by
  have h := ((perm_slots q).filter b.gate).map (Orbit.column b)
  have hm : b.gate ∘ q.f = a.gate := funext ab.marks
  have hc : Orbit.column b ∘ q.f = Orbit.column (Orbit.move a p) := funext ab.column
  rw [List.filter_map, List.map_map, hm, hc] at h
  exact h

theorem Matches.key (ab : Matches a b p q) :
    Orbit.key (Orbit.move a p) = Orbit.key b := by
  unfold Orbit.key
  rw [sort_agrees ab.fields]


/-- 'smaller a b' means exactly that the first unequal position favors a.
The moved and original tuples have the same length, so zero padding does
not change any comparison. -/
def smaller (a b : Layer) : Prop := ∃ i : Slot,
  (∀ j : Slot, j.val < i.val → key a j = key b j) ∧ key a i < key b i

private theorem minNat (P : Layer → Prop) (f : Layer → Nat) (nonempty : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  let R (m : Nat) := ∃ x, P x ∧ f x = m
  have go (m : Nat) (h : R m) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases lt : ∃ k, k < m ∧ R k
      · obtain ⟨k, smaller, e⟩ := lt
        exact ih k smaller e
      · obtain ⟨x, px, fx⟩ := h
        exact ⟨x, px, fun y py => Nat.le_of_not_lt
          (fun l => lt ⟨f y, fx ▸ l, y, py, rfl⟩)⟩
  obtain ⟨x, px⟩ := nonempty
  exact go (f x) ⟨x, px, rfl⟩

private theorem least (P : Layer → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬smaller y x := by
  have go (k : Nat) (hk : k ≤ 8) :
      ∃ x, P x ∧ ∀ i : Slot, i.val < k → ∀ y, P y →
        (∀ j : Slot, j.val < i.val → key y j = key x j) → key x i ≤ key y i := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := h
      exact ⟨x, hx, fun _ hi => by omega⟩
    | succ k ih =>
      obtain ⟨x, hx, minimal⟩ := ih (by omega)
      let i : Slot := ⟨k, hk⟩
      let Q (y : Layer) := P y ∧ ∀ j : Slot, j.val < k → key y j = key x j
      obtain ⟨z, ⟨hz, agree⟩, hzmin⟩ :=
        minNat Q (fun y => key y i) ⟨x, hx, fun _ _ => rfl⟩
      refine ⟨z, hz, ?_⟩
      intro t ht y hy before
      by_cases lt : t.val < k
      · rw [agree t lt]
        exact minimal t lt y hy (fun j hj => (before j hj).trans (agree j (Nat.lt_trans hj lt)))
      · have eq : t = i := Fin.ext (by change t.val = k; omega)
        subst t
        exact hzmin _ ⟨hy, fun j hj => (before j hj).trans (agree j hj)⟩
  obtain ⟨x, hx, minimal⟩ := go 8 (Nat.le_refl _)
  exact ⟨x, hx, fun y py ⟨i, agree, lt⟩ =>
    Nat.not_lt_of_ge (minimal i i.isLt y py agree) lt⟩

abbrev Emits := Hist → Layer → Prop
abbrev Stored := Hist → Relabel → Prop

/-- A path using emitted layers and surviving every orbit cut. -/
inductive Kept (emit : Emits) (stored : Stored) : Hist → Prop where
  | root : Kept emit stored []
  | next {A : Hist} {a : Layer} :
      Kept emit stored A → emit A a →
      (∀ p, stored A p → ¬smaller (move a p) a) → Kept emit stored (a :: A)

/-- A generated prefix before orbit pruning. The generator may impose a
particular order on all the old slots, so generation must only be assumed
after reaching the *represented* old prefix. -/
inductive Reached (emit : Emits) : Hist → Prop where
  | root : Reached emit []
  | next {A : Hist} {a : Layer} : Reached emit A → emit A a → Reached emit (a :: A)

theorem Kept.reached {e : Emits} {s : Stored} (h : Kept e s A) : Reached e A := by
  induction h with
  | root => exact .root
  | next _ he _ ih => exact .next ih he

/-- Intended interpretation: Good is membership in a prefix of a qualifying
physical graph, closed under renumbering *all* layer boundaries. Emission
is tested before the orbit cut. Generation may reorder the new destinations.
Storage need not be exhaustive, closed under composition, or even contain
the identity. No claim is made that the C++ graph meets these hypotheses. -/
structure Conditions (Good : Hist → Prop) (emit : Emits) (stored : Stored) : Prop where
  hereditary : ∀ {A a}, Good (a :: A) → Good A
  intrinsic : ∀ {A B p}, Good A → Iso A B p → Good B
  generates : ∀ {A a}, Reached emit A → Good (a :: A) → ∃ b q, emit A b ∧ Matches a b .ident q
  sound : ∀ {A p}, stored A p → Derived A p

variable {Good : Hist → Prop} {emit : Emits} {stored : Stored}

theorem covers (hc : Conditions Good emit stored) (ha : Good A) :
    ∃ B q, Iso A B q ∧ Kept emit stored B ∧ Good B := by
  induction A with
  | nil => exact ⟨[], .ident, .root, .root, ha⟩
  | cons x A ih =>
    obtain ⟨B, p, ab, kept, _⟩ := ih (hc.hereditary ha)
    -- Embed the old prefix once, then let its embedding vary while we
    -- minimize over all possible emitted labels for the new layer.
    let P (y : Layer) := emit B y ∧ ∃ q, Iso (x :: A) (y :: B) q
    have reemit (z : Layer) (r : Relabel) (h : Iso (x :: A) (z :: B) r) :
        ∃ y, P y ∧ key z = key y := by
      obtain ⟨y, q, em, match_y⟩ := hc.generates kept.reached (hc.intrinsic ha h)
      exact ⟨y, ⟨em, _, h.trans (.next (.refl B) match_y)⟩, match_y.key⟩
    obtain ⟨y, py, _⟩ := reemit (move x p) .ident (.next ab (.move x p))
    obtain ⟨z, ⟨em, q, az⟩, best⟩ := least P ⟨y, py⟩
    refine ⟨z :: B, q, az, .next kept em ?_, hc.intrinsic ha az⟩
    intro s hs smaller_z
    have bb := lift_boundary (hc.sound hs)
    have moved := az.trans (.next bb (.move z s))
    obtain ⟨w, pw, eq⟩ := reemit _ _ moved
    apply best w pw
    unfold smaller at *
    rwa [← eq]


/-! ## Labelled physical histories

Use fixed man names as ports. A whole layer acts by a permutation
containing one cycle for every marked group, fixing the idle men. The
same permutation works after relabelling the slots. This model deliberately
precedes the separate task of realizing a routing in a fixed port order. -/

abbrev Man := Fin 9
abbrev Boundary := Man → Slot

def cell (old new : Boundary) (i j : Slot) : Nat :=
  ((List.finRange 9).filter (fun m => decide (old m = i ∧ new m = j))).length

def Readout (a : Layer) (old new : Boundary) : Prop :=
  ∀ i j, a.count i j = cell old new i j

theorem Matches.readout {old new : Boundary} (ab : Matches a b p q)
    (ha : Readout a old new) : Readout b (p.f ∘ old) (q.f ∘ new) := by
  intro i j
  have cell_eq (k l : Slot) :
      cell (p.f ∘ old) (q.f ∘ new) (p k) (q l) = cell old new k l := by
    have pi (x y) : p x = p y ↔ x = y := ⟨fun h => p.inj h, congrArg p.f⟩
    have qi (x y) : q x = q y ↔ x = y := ⟨fun h => q.inj h, congrArg q.f⟩
    simp only [cell, Function.comp_apply, pi, qi]
  have h := (ab.edges (p.inv i) (q.inv j)).trans
    ((ha _ _).trans (cell_eq (p.inv i) (q.inv j)).symm)
  simpa using h

/-- All moves respect destination groups and the moved men are exactly
those in a marked group. Each marked group is one nonempty cycle. -/
structure Cycles (a : Layer) (new : Boundary) (u : Perm Man) : Prop where
  fixed : ∀ m, u m ≠ m ↔ a.gate (new m) = true
  stays : ∀ m, new (u m) = new m
  used : ∀ j, a.gate j = true → ∃ m, new m = j
  one : ∀ m n, a.gate (new m) = true → new m = new n → Port.Path u m n

theorem Matches.cycles {new : Boundary} {u : Perm Man} (ab : Matches a b p q)
    (ha : Cycles a new u) : Cycles b (q.f ∘ new) u := by
  refine ⟨fun m => ?_, fun m => congrArg q.f (ha.stays m), ?_, ?_⟩
  · simp only [Function.comp_apply, ab.marks, ha.fixed]
  · intro j hj
    have g : a.gate (q.inv j) = true := by rw [← ab.marks, Perm.app_inv]; exact hj
    obtain ⟨m, hm⟩ := ha.used _ g
    exact ⟨m, (congrArg q.f hm).trans (q.app_inv _)⟩
  · intro m n mark same
    exact ha.one m n ((ab.marks _).symm.trans mark) (q.inj same)

def physicalGate (u : Perm Man) : Port.Gate Man := ⟨u, .ident⟩

/-- The incident labels are current men. After a gate, the same men now
have their new women, and no partner may repeat. -/
inductive Physical : Hist → Boundary → Port.History Man → Prop where
  | root : Physical [] (fun _ => 0) Port.start
  | next {A : Hist} {a : Layer} {old new : Boundary}
      {h : Port.History Man} {u : Perm Man} :
      Physical A old h → Readout a old new → Cycles a new u →
      Port.NewPartners h (physicalGate u) →
      Physical (a :: A) new (Port.record h (physicalGate u))

theorem Iso.physical (ab : Iso A B p) {new : Boundary} {h : Port.History Man}
    (ha : Physical A new h) : Physical B (p.f ∘ new) h := by
  induction ab generalizing new h with
  | root => cases ha; exact .root
  | next _ xy ih =>
    cases ha with
    | next rest obs cyc fresh =>
      exact .next (ih rest) (xy.readout obs) (xy.cycles cyc) fresh

def Routable (A : Hist) : Prop := ∃ new h, Physical A new h

theorem Iso.routable (ab : Iso A B p) : Routable A ↔ Routable B := by
  constructor
  · rintro ⟨_, _, ha⟩
    exact ⟨_, _, ab.physical ha⟩
  · rintro ⟨_, _, hb⟩
    exact ⟨_, _, ab.symm.physical hb⟩


/-! ## Filters and the score on group unions

A trace records which boundary groups have been used by the chosen filter
after each layer. If an earlier selected gate supplied an input of a later
gate, that gate must be selected. At idle groups use is inherited, and
zero padded columns are forced unused. This formulation plays no role
in the proofs of the machine-level mask indexing or the transfer table. -/

abbrev Use := Slot → Prop
abbrev Trace := List Use

def push (p : Relabel) (D : Use) : Use := fun i => D (p.inv i)

@[simp] theorem push_at (p : Relabel) (D : Use) (i : Slot) :
    push p D (p i) = D i := by simp [push]

structure Extend (a : Layer) (before after : Use) : Prop where
  up : ∀ i j, a.count i j > 0 → before i → after j
  idle : ∀ j, a.gate j = false → after j → ∃ i, a.count i j > 0 ∧ before i

theorem Matches.extend {D E : Use} (ab : Matches a b p q) (h : Extend a D E) :
    Extend b (push p D) (push q E) := by
  constructor
  · intro i j count active
    have e := ab.edges (p.inv i) (q.inv j)
    rw [Perm.app_inv, Perm.app_inv] at e
    exact h.up _ _ (e ▸ count) active
  · intro j idle active
    have e := ab.marks (q.inv j)
    rw [Perm.app_inv] at e
    obtain ⟨i, edge, live⟩ := h.idle _ (e.symm.trans idle) active
    have count := ab.edges i (q.inv j)
    rw [Perm.app_inv] at count
    exact ⟨p i, count.symm ▸ edge, by rwa [push_at]⟩

inductive Used : Hist → Trace → Use → Prop where
  | root : Used [] [] (fun _ => False)
  | next {A : Hist} {a : Layer} {L : Trace} {D E : Use} :
      Used A L D → Extend a D E → Used (a :: A) (E :: L) E

private def consMap (p : Relabel) (f : Trace → Trace) : Trace → Trace
  | [] => []
  | D :: L => push p D :: f L

private def liftTrace (p : Relabel) (f : Perm Trace) : Perm Trace where
  f := consMap p f.f
  b := consMap p.inv f.b
  left L := by
    cases L with
    | nil => rfl
    | cons D L =>
      have back : push p.inv (push p D) = D := by
        funext i
        exact congrArg D (p.left i)
      simp only [consMap, back, f.left]
  right L := by
    cases L with
    | nil => rfl
    | cons D L =>
      have back : push p (push p.inv D) = D := by
        funext i
        exact congrArg D (p.right i)
      simp only [consMap, back, f.right]

theorem Iso.traces (ab : Iso A B p) :
    ∃ t : Perm Trace, ∀ L D, Used A L D → Used B (t L) (push p D) := by
  induction ab with
  | root =>
    refine ⟨.ident, ?_⟩
    intro L D h
    cases h
    exact .root
  | @next A B x y p q _ xy ih =>
    obtain ⟨f, ef⟩ := ih
    refine ⟨liftTrace q f, ?_⟩
    intro L D h
    cases h with
    | next old live => exact .next (ef _ _ old) (xy.extend live)

/-- At least k distinct supported traces. No numerical score, cap,
or finiteness lemma has to be trusted to obtain this invariant. -/
def AtLeast (A : Hist) (within : Use) (k : Nat) : Prop :=
  ∃ f : Fin k → Trace, Function.Injective f ∧ ∀ i,
    ∃ D, Used A (f i) D ∧ ∀ j, D j → within j

theorem Iso.atLeast {S T : Use} {k : Nat} (ab : Iso A B p)
    (cor : ∀ i, T (p i) ↔ S i) (ha : AtLeast A S k) : AtLeast B T k := by
  obtain ⟨f, inj, good⟩ := ha
  obtain ⟨t, et⟩ := ab.traces
  refine ⟨t.f ∘ f, fun _ _ e => inj (t.inj e), ?_⟩
  intro i
  obtain ⟨D, u, h⟩ := good i
  refine ⟨push p D, et _ _ u, ?_⟩
  intro j hj
  simpa using (cor (p.inv j)).mpr (h _ hj)

theorem Iso.atLeast_iff {S T : Use} (ab : Iso A B p)
    (cor : ∀ i, T (p i) ↔ S i) (k : Nat) : AtLeast A S k ↔ AtLeast B T k :=
  ⟨ab.atLeast cor, ab.symm.atLeast (fun i => by simpa using (cor (p.inv i)).symm)⟩

/-! ## Combined target and coverage -/

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def total (f : Slot → Nat) := ((List.finRange 8).map f).sum

theorem total_eq {f g : Slot → Nat} (p : Relabel) (h : ∀ i, g (p i) = f i) :
    total f = total g := by
  have t := (perm_slots p).map g
  rw [List.map_map, show g ∘ p.f = f from funext h] at t
  exact perm_sum t

def weight (a : Layer) : Nat :=
  total (fun j => if a.gate j then total (fun i => a.count i j) else 0)

theorem Matches.weight (ab : Matches a b p q) : Orbit.weight a = Orbit.weight b := by
  apply total_eq q
  intro j
  rw [ab.marks]
  have e := total_eq (f := fun i => a.count i j)
    (g := fun i => b.count i (q j)) p (fun i => ab.edges i j)
  rw [e]

def cost (A : Hist) : Nat := (A.map weight).sum

theorem Iso.cost (ab : Iso A B p) : Orbit.cost A = Orbit.cost B := by
  induction ab with
  | root => rfl
  | next _ xy ih =>
    simp only [Orbit.cost, List.map_cons, List.sum_cons, xy.weight] at *
    rw [ih]

/-- At the root only slot zero is occupied. Treat that source as marked. -/
def Active : Hist → Slot → Prop
  | [], i => i = 0
  | a :: _, i => a.gate i = true

theorem Iso.active (ab : Iso A B p) (i : Slot) :
    Active B (p i) ↔ Active A i := by
  cases ab with
  | root => exact Iff.rfl
  | next _ xy => simp only [Active, xy.marks]

/-- The normalized layering rules are essential. An arbitrary grouping of
idle couples or arbitrary postponement of disjoint events need not appear
in the graph, even if such a labelled history would be physically possible. -/
structure NormalStep (A : Hist) (a : Layer) : Prop where
  nonempty : ∃ j, a.gate j = true
  touches : ∀ j, a.gate j = true → ∃ i, Active A i ∧ a.count i j > 0
  noMerge : ∀ i k j, a.gate j = false → a.count i j > 0 → a.count k j > 0 → i = k
  noSplit : ∀ i j k, a.gate j = false → a.gate k = false →
    a.count i j > 0 → a.count i k > 0 → j = k

theorem NormalStep.transport (ab : Iso A B p) (xy : Matches a b p q)
    (ha : NormalStep A a) : NormalStep B b := by
  have gm (j : Slot) : a.gate (q.inv j) = b.gate j := by
    rw [← xy.marks, Perm.app_inv]
  have edge (i j : Slot) : a.count (p.inv i) (q.inv j) = b.count i j := by
    rw [← xy.edges, Perm.app_inv, Perm.app_inv]
  constructor
  · obtain ⟨j, g⟩ := ha.nonempty
    exact ⟨q j, (xy.marks _).trans g⟩
  · intro j hj
    obtain ⟨i, live, cnt⟩ := ha.touches _ ((gm _).trans hj)
    refine ⟨p i, (ab.active i).mpr live, ?_⟩
    have e := xy.edges i (q.inv j)
    rw [Perm.app_inv] at e
    rwa [e]
  · intro i k j idle c d
    apply p.inv.inj
    exact ha.noMerge _ _ _ ((gm _).trans idle)
      (by rwa [edge]) (by rwa [edge])
  · intro i j k g h c d
    apply q.inv.inj
    exact ha.noSplit (p.inv i) _ _ ((gm _).trans g) ((gm _).trans h)
      (by rwa [edge]) (by rwa [edge])

inductive Layered : Hist → Prop where
  | root : Layered []
  | next {A : Hist} {a : Layer} : Layered A → NormalStep A a → Layered (a :: A)

theorem Iso.layered (ab : Iso A B p) (ha : Layered A) : Layered B := by
  induction ab with
  | root => exact .root
  | next ab xy ih =>
    cases ha with
    | next rest step => exact .next (ih rest) (step.transport ab xy)

def Qualifies (K goal : Nat) (A : Hist) : Prop :=
  Layered A ∧ Routable A ∧ cost A = K ∧ AtLeast A (fun _ => True) goal

theorem Iso.qualifies (ab : Iso A B p) (K goal : Nat) :
    Qualifies K goal A ↔ Qualifies K goal B := by
  unfold Qualifies
  rw [show Layered A ↔ Layered B from ⟨ab.layered, ab.symm.layered⟩, ab.routable, ab.cost, ab.atLeast_iff (S := fun _ => True)
    (T := fun _ => True) (fun _ => Iff.rfl)]

/-- A prefix is relevant if it has some qualifying continuation. -/
def Relevant (K goal : Nat) (A : Hist) : Prop :=
  ∃ tail : Hist, Qualifies K goal (tail ++ A)

theorem Iso.append (ab : Iso A B p) (tail : Hist) :
    ∃ tail' q, Iso (tail ++ A) (tail' ++ B) q := by
  induction tail with
  | nil => exact ⟨[], p, ab⟩
  | cons x xs ih =>
    obtain ⟨ys, q, eq⟩ := ih
    exact ⟨move x q :: ys, .ident, .next eq (.move x q)⟩

theorem Iso.relevant {K goal : Nat} (ab : Iso A B p) (h : Relevant K goal A) :
    Relevant K goal B := by
  obtain ⟨tail, good⟩ := h
  obtain ⟨tail', _, ext⟩ := ab.append tail
  exact ⟨tail', (ext.qualifies _ _).mp good⟩

theorem relevant_tail {K goal : Nat} (h : Relevant K goal (a :: A)) :
    Relevant K goal A := by
  obtain ⟨tail, good⟩ := h
  exact ⟨tail ++ [a], by simpa only [List.append_assoc, List.singleton_append] using good⟩

/-- Any qualifying incidence history has a qualifying representative that
survives all prefix cuts. The remaining premises state (i) generation before
orbit pruning, up to column ordering, and (ii) faithful storage of symmetries.
No hypothesis requires completeness of the stored automorphism groups. -/
theorem qualifying_representative {K goal : Nat}
    (gen : ∀ {B y}, Reached emit B → Relevant K goal (y :: B) →
      ∃ z q, emit B z ∧ Matches y z .ident q)
    (store : ∀ {B p}, stored B p → Derived B p)
    (h : Qualifies K goal A) :
    ∃ B p, Iso A B p ∧ Kept emit stored B ∧ Qualifies K goal B := by
  have hc : Conditions (Relevant K goal) emit stored :=
    ⟨relevant_tail, fun ha iso => iso.relevant ha, gen, store⟩
  obtain ⟨B, p, ab, kept, _⟩ := covers (A := A) hc ⟨[], h⟩
  exact ⟨B, p, ab, kept, (ab.qualifies _ _).mp h⟩


/-! ## A small executable verifier for individual orbit prunes

An untrusted witness gives one pair of forward and inverse table words per
layer, newest first. Recomputing the previous group closure is unnecessary.
An invalid witness fails to prune, even when malformed. Witness extraction
and connecting these tests to a particular search ledger are separate. -/

abbrev Words := Nat × Nat
abbrev ProofPath := List Words

/-- A nibble in slot i. -/
def digit (word : Nat) (i : Slot) := (word / 16 ^ i.val) % 16

def readMap (word : Nat) : Slot → Slot :=
  fun i => ⟨digit word i % 8, Nat.mod_lt _ (by decide)⟩

/-- Both words must encode mutually inverse tables with eight valid digits.
The modulo in readMap only supplies a total function for malformed input. -/
def decode (w : Words) : Option Relabel :=
  if h : (w.1 < 4294967296 ∧ w.2 < 4294967296) ∧
      (∀ i : Slot, digit w.1 i < 8 ∧ digit w.2 i < 8) ∧
      (∀ i, readMap w.2 (readMap w.1 i) = i) ∧
      (∀ i, readMap w.1 (readMap w.2 i) = i) then
    some ⟨readMap w.1, readMap w.2, h.2.2.1, h.2.2.2⟩
  else none

instance compareDec (a : Layer) (p q : Relabel) : Decidable (Compared a p q) := by
  unfold Compared
  infer_instance

instance smallerDec (a b : Layer) : Decidable (smaller a b) := by
  unfold smaller
  infer_instance

def checkPath : Hist → ProofPath → Option Relabel
  | [], [] => some .ident
  | x :: xs, w :: ws =>
    match checkPath xs ws, decode w with
    | some p, some q => if Compared x p q then some q else none
    | _, _ => none
  | _, _ => none

theorem checkPath_sound {ws : ProofPath} (h : checkPath A ws = some p) :
    Derived A p := by
  induction A generalizing ws p with
  | nil =>
    cases ws with
    | nil =>
      simp only [checkPath, Option.some.injEq] at h
      exact h ▸ Derived.identity []
    | cons => simp [checkPath] at h
  | cons x xs ih =>
    cases ws with
    | nil => simp [checkPath] at h
    | cons w ws =>
      rw [checkPath] at h
      cases prev : checkPath xs ws with
      | none => simp [prev] at h
      | some u =>
        cases cur : decode w with
        | none => simp [prev, cur] at h
        | some v =>
          by_cases cmp : Compared x u v
          · simp [prev, cur, cmp] at h
            subst v
            exact .advance (ih prev) cmp
          · simp [prev, cur, cmp] at h

def reject (A : Hist) (a : Layer) (ws : ProofPath) : Bool :=
  match checkPath A ws with
  | none => false
  | some p => decide (smaller (move a p) a)

theorem reject_sound {ws : ProofPath} (h : reject A a ws = true) :
    ∃ p, Derived A p ∧ smaller (move a p) a := by
  unfold reject at h
  cases chk : checkPath A ws with
  | none => simp [chk] at h
  | some p =>
    exact ⟨p, checkPath_sound chk, by simpa [chk] using h⟩

/-- A stronger orbit rule than production. Try every derived permutation,
regardless of whether the search actually saved it. A surviving path has
no accepting rejection certificate for *any* of its prefix extensions. -/
inductive Unrejected (emit : Emits) : Hist → Prop where
  | root : Unrejected emit []
  | next {A : Hist} {x : Layer} : Unrejected emit A → emit A x →
      (∀ ws, reject A x ws = false) → Unrejected emit (x :: A)

theorem Kept.unrejected (h : Kept emit Derived A) : Unrejected emit A := by
  induction h with
  | root => exact .root
  | @next A x _ em no ih =>
    refine .next ih em ?_
    intro ws
    cases chk : reject A x ws with
    | false => rfl
    | true =>
      obtain ⟨p, der, small⟩ := reject_sound chk
      exact (no p der small).elim

theorem verified_representative {K goal : Nat}
    (gen : ∀ {B y}, Reached emit B → Relevant K goal (y :: B) →
      ∃ z q, emit B z ∧ Matches y z .ident q)
    (h : Qualifies K goal A) :
    ∃ B p, Iso A B p ∧ Unrejected emit B ∧ Qualifies K goal B := by
  obtain ⟨B, p, ab, kept, ok⟩ :=
    qualifying_representative (stored := Derived) gen (fun h => h) h
  exact ⟨B, p, ab, kept.unrejected, ok⟩

/-! ## Incremental verification

At a fixed prefix, each nontrivial child witness may refer to a single
index into its parent's checked list. No completeness or uniqueness of
this list is needed. The list belongs to this one prefix. -/
abbrev Table := List Relabel
abbrev Entry := Nat × Words

def Certified (A : Hist) (table : Table) : Prop := ∀ p ∈ table, Derived A p

theorem initial_table : Certified [] [.ident] := by
  intro p hp
  have e : p = .ident := List.mem_singleton.mp hp
  exact e.symm ▸ Derived.identity []

def advanceOne (table : Table) (a : Layer) (e : Entry) : Option Relabel :=
  match table[e.1]?, decode e.2 with
  | some p, some q => if Compared a p q then some q else none
  | _, _ => none

def advanceTable (table : Table) (a : Layer) (claims : List Entry) : Table :=
  Perm.ident :: claims.filterMap (advanceOne table a)

theorem advance_certified {table : Table} (old : Certified A table)
    (a : Layer) (claims : List Entry) :
    Certified (a :: A) (advanceTable table a claims) := by
  intro q hq
  rcases List.mem_cons.mp hq with eq | h
  · exact eq.symm ▸ Derived.identity _
  obtain ⟨e, _, valid⟩ := List.mem_filterMap.mp h
  unfold advanceOne at valid
  cases prev : table[e.1]? with
  | none => simp [prev] at valid
  | some p =>
    cases cur : decode e.2 with
    | none => simp [prev, cur] at valid
    | some r =>
      by_cases cmp : Compared a p r
      · simp [prev, cur, cmp] at valid
        subst r
        exact .advance (old p (List.mem_of_getElem? prev)) cmp
      · simp [prev, cur, cmp] at valid

def rejectIndex (table : Table) (a : Layer) (index : Nat) : Bool :=
  match table[index]? with
  | none => false
  | some p => decide (smaller (move a p) a)

theorem rejectIndex_sound {table : Table} {index : Nat}
    (cert : Certified A table) (h : rejectIndex table a index = true) :
    ∃ p, Derived A p ∧ smaller (move a p) a := by
  unfold rejectIndex at h
  cases prev : table[index]? with
  | none => simp [prev] at h
  | some p =>
    exact ⟨p, cert p (List.mem_of_getElem? prev), by simpa [prev] using h⟩

theorem Kept.index_live {table : Table} (cert : Certified A table)
    (h : Kept emit Derived (a :: A)) (index : Nat) :
    rejectIndex table a index = false := by
  cases h with
  | next _ _ keep =>
    cases r : rejectIndex table a index with
    | false => rfl
    | true =>
      obtain ⟨p, hp, lt⟩ := rejectIndex_sound cert r
      exact (keep p hp lt).elim

/-- The verifier can accept arbitrary untrusted lists of proposed entries,
and an arbitrary proposed rejection index at each extension. -/
abbrev Claims := Hist → Layer → List Entry
abbrev Pick := Hist → Layer → Nat

def computed (claims : Claims) : Hist → Table
  | [] => [.ident]
  | x :: xs => advanceTable (computed claims xs) x (claims xs x)

theorem computed_certified (claims : Claims) (A : Hist) : Certified A (computed claims A) := by
  induction A with
  | nil => exact initial_table
  | cons _ _ ih => exact advance_certified ih _ _

inductive Visited (emit : Emits) (claims : Claims) (pick : Pick) : Hist → Prop where
  | root : Visited emit claims pick []
  | next {A : Hist} {a : Layer} :
      Visited emit claims pick A → emit A a →
      rejectIndex (computed claims A) a (pick A a) = false →
      Visited emit claims pick (a :: A)

theorem Kept.visited (claims : Claims) (pick : Pick) (h : Kept emit Derived A) :
    Visited emit claims pick A := by
  induction h with
  | root => exact .root
  | next prev em rule ih =>
    exact .next ih em ((Kept.next prev em rule).index_live (computed_certified _ _) _)

/-- No soundness assumptions on either the symmetry tables or the rejection
indices are needed if every skipped candidate is checked as above. -/
theorem exclusion {K goal : Nat} (claims : Claims) (pick : Pick)
    (gen : ∀ {B y}, Reached emit B → Relevant K goal (y :: B) →
      ∃ z q, emit B z ∧ Matches y z .ident q)
    (done : ∀ B, Visited emit claims pick B → ¬Qualifies K goal B) :
    ∀ A, ¬Qualifies K goal A := by
  intro A ha
  obtain ⟨B, _, _, kept, passes⟩ :=
    qualifying_representative (stored := Derived) gen (fun h => h) ha
  exact done B (kept.visited claims pick) passes

/-! ## Kernel smoke tests

Two initial disjoint swaps, then a swap using one man from the second
group and one untouched man. Swapping the first two groups moves the
single marked column from 0x110 to 0x101. Exchanging the idle slot with
a marked group, or providing an inconsistent inverse, must not prune. -/
namespace Example

def first : Layer where
  gate j := decide (j.val < 2)
  count i j := if i.val = 0 then
    (if j.val < 2 then 2 else if j.val = 2 then 5 else 0) else 0
  small i j := by split <;> (try split) <;> (try split) <;> decide

def second : Layer where
  gate j := decide (j.val = 0)
  count i j := if j.val = 0 ∧ (i.val = 1 ∨ i.val = 2) then 1
    else if j.val = 1 ∧ i.val = 1 then 1
    else if j.val = 2 ∧ i.val = 0 then 2
    else if j.val = 3 ∧ i.val = 2 then 4 else 0
  small i j := by repeat' first | split | decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem pruned : reject [first] second [(0x76543201,0x76543201)] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem bad_match : reject [first] second [(0x76543120,0x76543120)] = false := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem bad_inverse : reject [first] second [(0x76543201,0x76543210)] = false := by decide

/- Attempting to swap idle columns one and two preserves every gate
marker and the (only) gate column of the second layer, but is unsound.
The full column test rejects this attempted automorphism. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem bad_idle :
    (checkPath [second,first] [(0x76543120,0x76543120),
      (0x76543210,0x76543210)]).isNone = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem incremental :
    rejectIndex (advanceTable [.ident] first [(0,0x76543201,0x76543201)])
      second 1 = true := by decide +kernel

end Example

#print axioms Example.pruned
#print axioms Example.bad_match
#print axioms Example.bad_inverse
#print axioms Example.bad_idle
#print axioms Example.incremental
#print axioms advance_certified
#print axioms rejectIndex_sound
#print axioms Kept.index_live
#print axioms exclusion
#print axioms pack_inj
#print axioms lift_boundary
#print axioms Matches.key
#print axioms covers
#print axioms Iso.physical
#print axioms Iso.routable
#print axioms Iso.atLeast_iff
#print axioms Iso.layered
#print axioms Iso.cost
#print axioms qualifying_representative
#print axioms checkPath_sound
#print axioms reject_sound
#print axioms verified_representative
end Orbit
