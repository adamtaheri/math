import Port

/-!
Semantic negative certificates for nine-port words. AI-assisted, OpenAI Codex.

A word lists the *ports* of each gate, in chronological order.  The Boolean
search is independent of the numerical and graph computations. It uses an
incoming off-diagonal matrix, as in Port.success. It checks both placements
for a swap; in the other cases it enumerates partner and output permutations
on the indicated support. A cycle filter uses closure under the partner map.
Only the direction needed to certify a rejection is asserted. No assumptions
about the gates (including size, order, or uniqueness of the listed ports)
are needed to use reject.
-/

namespace RouteAll

abbrev P := Fin 9
abbrev Word := List (List (Fin 9))
def plan (w : Word) : Port.Plan (Fin 9) := w.map (fun l i => i ∈ l)

abbrev Bits := P → P → Bool
def denotes (B : Bits) : Port.Mat P := fun i j => B i j = true
def push (B : Bits) (p q : P → P) : Bits := fun i j =>
  i != j && (q i == p (q j) || B (q i) (p (q j)))

theorem push_spec (B : Bits) (g : Port.Gate P) :
    denotes (push B g.p.f g.q.f) = Port.update (denotes B) g := by
  funext i j
  apply propext
  simp only [denotes, push, Port.update, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]

/-- Try images for the listed arguments without replacement. The callback
receives the chosen map, extended by the identity. Failed cell tests prune
before the rest of a permutation is considered. -/
def choose (ok : P → P → Bool) : List P → List P → ((P → P) → Bool) → Bool
  | [], _, k => k id
  | x :: xs, pool, k =>
    pool.any fun y => ok x y &&
      choose ok xs (pool.erase y) (fun f => k (fun i => if i == x then y else f i))

def cut (xs : List P) (f : P → P) (i : P) : P := if i ∈ xs then f i else i

theorem choose_hits (ok : P → P → Bool) (r : Port.Perm P)
    (xs pool : List P) (k : (P → P) → Bool)
    (nd : xs.Nodup) (maps : ∀ i ∈ xs, r i ∈ pool)
    (tests : ∀ i ∈ xs, ok i (r i) = true)
    (yes : k (cut xs r.f) = true) : choose ok xs pool k = true := by
  induction xs generalizing pool k with
  | nil =>
    have h : cut [] r.f = id := by funext i; simp [cut]
    rw [h] at yes
    exact yes
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [choose, List.any_eq_true]
    refine ⟨r x, maps x (.head _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨tests x (.head _), ih _ _ tail ?_ ?_ ?_⟩
    · intro i hi
      have ne : r i ≠ r x := fun e => fresh (r.inj e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (maps i (.tail _ hi))
    · exact fun i hi => tests i (.tail _ hi)
    · have h : (fun i => if i == x then r x else cut xs r.f i) =
          cut (x :: xs) r.f := by
        funext i
        by_cases e : i = x
        · subst i; simp [cut]
        · simp [cut, e]
      change k _ = true
      rwa [h]

def ports (l : List P) := (List.finRange 9).filter (fun i => l.contains i)

theorem mem_ports (i : P) (l : List P) : i ∈ ports l ↔ i ∈ l := by
  simp only [ports, List.mem_filter, List.mem_finRange, true_and, List.contains_iff_mem]

theorem choose_supported (ok : P → P → Bool) (l : List P) (r : Port.Perm P)
    (k : (P → P) → Bool) (supp : Port.Supported r (fun i => i ∈ l))
    (tests : ∀ i ∈ l, ok i (r i) = true)
    (yes : k r.f = true) : choose ok (ports l) (ports l) k = true := by
  refine choose_hits ok r _ _ _ (List.filter_sublist.nodup (List.nodup_finRange _)) ?_ ?_ ?_
  · intro i hi
    exact (mem_ports _ _).mpr ((supp.maps i).mpr ((mem_ports _ _).mp hi))
  · exact fun i hi => tests i ((mem_ports _ _).mp hi)
  · have h : cut (ports l) r.f = r.f := by
      funext i
      unfold cut
      simp only [mem_ports]
      split
      · rfl
      · exact (supp i ‹_›).symm
    rwa [h]

/-- Reject a partner permutation if the explored orbit is closed yet misses
another port of the gate. This avoids needing any period bound for soundness. -/
def orbit (p : P → P) (x : P) : Nat → List P
  | 0 => [x]
  | n + 1 => x :: orbit p (p x) n

def cycleTest (l : List P) (p : P → P) : Bool :=
  match l with
  | [] => false
  | a :: rest =>
    let seen := orbit p a rest.length
    !(seen.all (fun i => seen.contains (p i))) || rest.all (fun i => seen.contains i)

theorem path_stays {p : Port.Perm P} {a b : P} (s : List P)
    (closed : ∀ i ∈ s, p i ∈ s) (path : Port.Path p a b) : a ∈ s → b ∈ s := by
  induction path with
  | refl => exact id
  | step i => exact closed i
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

theorem cycleTest_hits (l : List P) (g : Port.Gate P)
    (ha : Port.Allowed (fun i => i ∈ l) g) : cycleTest l g.p.f = true := by
  cases l with
  | nil => exact (by simpa using ha.nonempty : False).elim
  | cons a rest =>
    let s := orbit g.p.f a rest.length
    have ha' : a ∈ s := by
      unfold s
      cases rest.length <;> simp [orbit]
    change (!(s.all (fun i => s.contains (g.p i))) ||
        rest.all (fun i => s.contains i)) = true
    rw [Bool.or_eq_true]
    by_cases closed : s.all (fun i => s.contains (g.p i)) = true
    · right
      rw [List.all_eq_true] at closed ⊢
      intro i hi
      apply List.contains_iff_mem.mpr
      exact path_stays s (fun j hj => List.contains_iff_mem.mp (closed j hj))
        (ha.one a i (.head _) (.tail _ hi)) ha'
    · left
      rw [Bool.eq_false_iff.mpr closed]; rfl

def general (B : Bits) (l : List P) (k : Bits → Bool) : Bool :=
  let s := ports l
  choose (fun i j => i != j && !B i j) s s (fun p =>
    cycleTest l p && choose (fun _ _ => true) s s (fun q => k (push B p q)))

theorem general_hits (B : Bits) (l : List P) (g : Port.Gate P) (k : Bits → Bool)
    (ha : Port.Allowed (fun i => i ∈ l) g) (hl : Port.legal (denotes B) g)
    (yes : k (push B g.p.f g.q.f) = true) : general B l k = true := by
  have hp : Port.Supported g.p (fun i => i ∈ l) := by
    intro i hi
    exact Classical.byContradiction fun ne => hi ((ha.support i).mpr ne)
  unfold general
  refine choose_supported _ _ _ _ hp ?_ ?_
  · intro i hi
    have ne := (ha.support i).mp hi
    have nf : B i (g.p i) = false := Bool.eq_false_iff.mpr (hl i ne)
    simp [Ne.symm ne, nf]
  · rw [Bool.and_eq_true]
    exact ⟨cycleTest_hits l g ha,
      choose_supported _ _ _ _ ha.outputs (fun _ _ => rfl) yes⟩

def flipAt (a b i : P) : P := if i == a then b else if i == b then a else i

def swapStep (B : Bits) (a b : P) (k : Bits → Bool) : Bool :=
  !B a b && !B b a &&
    (k (fun i j => i != j && (i == flipAt a b j || B i (flipAt a b j))) ||
     k (fun i j => i != j && (flipAt a b i == j || B (flipAt a b i) j)))

theorem swapStep_hits (B : Bits) (a b : P) (g : Port.Gate P) (k : Bits → Bool)
    (ab : a ≠ b) (ha : Port.Allowed (fun i => i ∈ [a,b]) g)
    (hl : Port.legal (denotes B) g)
    (yes : k (push B g.p.f g.q.f) = true) : swapStep B a b k = true := by
  have ea : (fun i => i ∈ [a,b]) = Port.two a b := by
    funext i; simp [Port.two]
  rw [ea] at ha
  obtain ⟨pa,pb,fix⟩ := Port.swap_p ab ha
  have ep : g.p.f = flipAt a b := by
    funext i
    by_cases e : i = a
    · subst i; simp [flipAt,pa]
    by_cases f : i = b
    · subst i; simp [flipAt,pb,e]
    have ho : ¬Port.two a b i := fun h => h.elim e f
    simp [flipAt,fix i ho,e,f]
  obtain ⟨c,d⟩ := (Port.swap_legal _ ab ha).mp hl
  unfold swapStep
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  refine ⟨⟨Bool.eq_false_iff.mpr c, Bool.eq_false_iff.mpr d⟩,?_⟩
  unfold push at yes
  rcases Port.swap_q ab ha with hq | hq
  · left
    simpa only [hq,ep] using yes
  · right
    have hpq (j : P) : g.p (g.q j) = j := by
      rw [hq, Port.swap_invol ab ha]
    simp only [hpq] at yes
    simpa only [hq,ep] using yes

def advance (B : Bits) (l : List P) (k : Bits → Bool) : Bool :=
  match l with
  | [a,b] => if a == b then general B l k else swapStep B a b k
  | _ => general B l k

theorem advance_hits (B : Bits) (l : List P) (g : Port.Gate P) (k : Bits → Bool)
    (ha : Port.Allowed (fun i => i ∈ l) g) (hl : Port.legal (denotes B) g)
    (yes : k (push B g.p.f g.q.f) = true) : advance B l k = true := by
  unfold advance
  split
  · rename_i a b
    split
    · exact general_hits _ _ _ _ ha hl yes
    · exact swapStep_hits _ _ _ _ _ (fun e => ‹¬(a == b) = true› (beq_iff_eq.mpr e)) ha hl yes
  · exact general_hits _ _ _ _ ha hl yes

def feasible (B : Bits) : Word → Bool
  | [] => true
  | l :: w => advance B l (fun C => feasible C w)

theorem feasible_of_success (w : Word) (B : Bits) :
    Port.success (denotes B) (plan w) → feasible B w = true := by
  induction w generalizing B with
  | nil => exact fun _ => rfl
  | cons l w ih =>
    rintro ⟨g,ha,hl,tail⟩
    rw [feasible]
    apply advance_hits _ _ g _ ha hl
    apply ih
    rw [push_spec]
    exact tail

/- The first pairwise disjoint swaps need no branching.  Both placements
of fresh inputs give exactly the same matrix.  The test falls back to the
ordinary search at the first overlap or non-swap. -/

def addPair (B : Bits) (a b : P) : Bits := fun i j =>
  (i == a && j == b) || (i == b && j == a) || B i j

def touch (used : P → Bool) (a b : P) : P → Bool := fun i =>
  i == a || i == b || used i

def warm (B : Bits) (used : P → Bool) : Word → Bool
  | [] => true
  | l :: w =>
    match l with
    | [a,b] =>
      if a == b || used a || used b then feasible B (l :: w)
      else warm (addPair B a b) (touch used a b) w
    | _ => feasible B (l :: w)

def untouched (B : Bits) (used : P → Bool) :=
  ∀ i, used i = false → Port.Fresh (denotes B) i

theorem untouched_step (B : Bits) (used : P → Bool) (a b : P) (h : untouched B used) :
    untouched (addPair B a b) (touch used a b) := by
  intro i hi j
  simp [touch] at hi
  obtain ⟨⟨ia, ib⟩, u⟩ := hi
  obtain ⟨x, y⟩ := h i u j
  simp [denotes,addPair,ia,ib] at x y ⊢
  exact ⟨x,y⟩

theorem fresh_pair (B : Bits) (g : Port.Gate P) (a b : P) (ab : a ≠ b)
    (ha : Port.Allowed (fun i => i ∈ [a,b]) g)
    (hl : Port.legal (denotes B) g) (hc : Port.clear (denotes B))
    (fa : Port.Fresh (denotes B) a) (fb : Port.Fresh (denotes B) b) :
    Port.update (denotes B) g = denotes (addPair B a b) := by
  have ea : (fun i => i ∈ [a,b]) = Port.two a b := by
    funext i; simp [Port.two]
  rw [ea] at ha
  obtain ⟨pa,pb,fix⟩ := Port.swap_p ab ha
  have rp : Port.rowSwap (denotes B) g.p = denotes B := by
    funext i j
    apply propext
    unfold Port.rowSwap
    by_cases h : Port.two a b i
    · rcases h with h | h <;> subst i
      · rw [pa]; exact iff_of_false (fb j).1 (fa j).1
      · rw [pb]; exact iff_of_false (fa j).1 (fb j).1
    · rw [fix i h]
  have cp : Port.colSwap (denotes B) g.p = denotes B := by
    funext i j
    apply propext
    unfold Port.colSwap
    by_cases h : Port.two a b j
    · rcases h with h | h <;> subst j
      · rw [pa]; exact iff_of_false (fb i).2 (fa i).2
      · rw [pb]; exact iff_of_false (fa i).2 (fb i).2
    · rw [fix j h]
  have eq : Port.join (denotes B) (Port.cross a b) = denotes (addPair B a b) := by
    funext i j
    simp only [Port.join, Port.cross, denotes, addPair, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    exact propext or_comm
  rcases Port.swap_update hc hl ab ha with h|h
  · rw [h,rp,eq]
  · rw [h,cp,eq]

theorem warm_of_success (w : Word) (B : Bits) (used : P → Bool) (h : untouched B used)
    (hc : Port.clear (denotes B)) (hit : Port.success (denotes B) (plan w)) :
    warm B used w = true := by
  induction w generalizing B used with
  | nil => rfl
  | cons l w ih =>
    by_cases pair : ∃ a b, l = [a,b]
    · obtain ⟨a,b,rfl⟩ := pair
      rw [warm.eq_2]
      split
      · exact feasible_of_success _ _ hit
      · rename_i ss
        simp at ss
        obtain ⟨⟨ab,ua⟩,ub⟩ := ss
        obtain ⟨g,ha,hl,tail⟩ := hit
        have e := fresh_pair B g a b ab ha hl hc (h a ua) (h b ub)
        have cc := Port.clear_update (denotes B) g
        rw [e] at tail cc
        exact ih _ _ (untouched_step _ _ _ _ h) cc tail
    · rw [warm.eq_3 _ _ _ _ (fun a b e => pair ⟨a,b,e⟩)]
      exact feasible_of_success _ _ hit

def blocked (w : Word) : Bool := !warm (fun _ _ => false) (fun _ => false) w

theorem reject (w : Word) : blocked w = true → ¬ Port.physical Port.start (plan w) := by
  intro h hp
  apply (Bool.not_eq.mp h)
  apply warm_of_success
  · intro i _ j; simp [denotes]
  · intro i; simp [denotes]
  have he : denotes (fun _ _ => false) = (fun _ _ => False) := by
    funext i j
    simp [denotes]
  rw [he]
  exact (Port.from_empty _).mp hp

#print axioms reject

theorem kernel_swap : ¬ Port.physical Port.start (plan [[0,1],[0,1]]) := by
  apply reject
  decide +kernel

theorem kernel_three : ¬ Port.physical Port.start (plan [[1,4,8],[4,8]]) := by
  apply reject
  decide +kernel

/- Here ignoring the one-cycle constraint could let a spurious route
through. With identity output orders, after the cycle (0 1 2) and the
swap (0 3), the disconnected permutation (0 1)(2 3) passes the cell test.
All actual four-cycles fail, for all choices at the first two gates. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem kernel_mixed : ¬ Port.physical Port.start (plan [[0,1,2],[0,3],[0,1,2,3]]) := by
  apply reject
  decide +kernel
#print axioms kernel_mixed

/- Fifteen-gate obstruction appearing in the cost-62 example.  Only
the stated word is evaluated here, independently of its provenance. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem kernel_62 : ¬ Port.physical Port.start (plan
    [[0,1],[2,3],[4,5],[6,7],[4,8],[0,2],[1,3],[5,6],
     [4,7],[8,5],[0,1],[2,3],[4,6],[7,8],[4,5]]) := by
  apply reject
  decide +kernel
#print axioms kernel_62

/-- In the example above, the last bijection is a derangement and all
its requested cells are free, but its two orbits fail the cycle test. -/
theorem kernel_disconnected :
    let p : P → P := fun i => if i == 0 then 1 else if i == 1 then 2 else if i == 2 then 0 else i
    let B := push (push (fun _ _ => false) p id) (flipAt 0 3) id
    let r := flipAt 0 1 ∘ flipAt 2 3
    ([0,1,2,3].all (fun i => i != r i && !B i (r i) && r (r i) == i) &&
      !cycleTest [0,1,2,3] r) = true := by
  decide +kernel
#print axioms kernel_disconnected

theorem kernel_positive : blocked [[1,4,8],[3,5],[2,8],[0,7],[0,6]] = false := by
  decide +kernel

#print axioms kernel_swap
#print axioms kernel_three
#print axioms kernel_positive

end RouteAll
