import Maximum
import Realize
import Port

/-!
# From stable-matching walks to normalized gate routing

The gate supports use the nine men as wires at first. Adjacent gates on
disjoint supports may then commute, and the wires may be reassigned at
each gate. The latter operation fixes every idle wire. These are operations
on an entire plan, without imposing invariance of any labelled realization.
No C++ execution or numerical bound is assumed.

Prepared using OpenAI Codex under the author’s direction.
-/

namespace MarriageChain.Nine.Trace
open Classical Port
noncomputable section

abbrev Wire := Fin 9
abbrev Sets := Nat → Domain 9

def segment (S : Sets) (k : Nat) : Nat → Plan Wire
  | 0 => []
  | n+1 => S k :: segment S (k+1) n

def empty : Mat Wire := fun _ _ => False

/-- The man at i met the current partner of j by time k.
The diagonal is intentionally suppressed. -/
def board (W : Walk) (k : Nat) : Mat Wire :=
  fun i j => i ≠ j ∧ ∃ a, a ≤ k ∧ W.x a i = W.x k j

variable {W : Walk} {t k : Nat}

theorem board_clear (W : Walk) (k : Nat) : clear (board W k) :=
  fun _ e => e.1 rfl

theorem initial (L : Legal W t) : board W 0 = empty := by
  funext i j
  apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨ne,a,ha,e⟩
  rw [show a = 0 by omega] at e
  exact ne ((L.permutations 0).1 _ _ e)

def assign (L : Legal W t) (k : Nat) : Perm Wire :=
  let b := fun w => choose ((L.permutations k).2 w)
  let rt : ∀ w, W.x k (b w) = w := fun w => choose_spec ((L.permutations k).2 w)
  ⟨W.x k,b,fun _ => (L.permutations k).1 _ _ (rt _),rt⟩

/-- A walk's canonical gate keeps men at their own ports. -/
def gate (L : Legal W t) (k : Nat) : Gate Wire :=
  ⟨(assign L k).inv.comp (assign L (k+1)),.ident⟩

theorem takes (L : Legal W t) (k : Nat) (i : Wire) :
    W.x k ((gate L k).p i) = W.x (k+1) i :=
  (assign L k).app_inv ((assign L (k+1)) i)

theorem active (L : Legal W t) (k : Nat) (i : Wire) :
    moves W k i ↔ (gate L k).p i ≠ i := by
  unfold moves
  rw [← takes L k i]
  exact ⟨fun h e => h (congrArg (W.x k) e.symm),
         fun h e => h ((L.permutations k).1 _ _ e.symm)⟩

/-- SingleCycle gives precisely one nonempty active orbit, including
the wrap at the last element of the cycle. -/
theorem gate_allowed (L : Legal W t) (hk : k < W.len) :
    Allowed (moves W k) (gate L k) := by
  obtain ⟨m,hm,_,a,_,step,diff⟩ := L.cycles k hk
  let s : Fin m := ⟨0,by omega⟩
  refine ⟨⟨a s,(diff _).mpr ⟨s,rfl⟩⟩,active L k,?_,fun _ _ => rfl⟩
  intro i j hi hj
  obtain ⟨b,rfl⟩ := (diff i).mp hi
  obtain ⟨c,rfl⟩ := (diff j).mp hj
  have follows (d : Fin m) : (gate L k).p (a d) = a (next d) :=
    (L.permutations k).1 _ _ ((takes L k _).trans (step d))
  apply cycle_propagation (fun d => Port.Path (gate L k).p (a b) (a d)) _ b (.refl _) c
  intro d h
  exact .trans h (by rw [← follows]; exact .step _)

theorem gate_legal (L : Legal W t) (hk : k < W.len) :
    legal (board W k) (gate L k) := by
  rintro i change ⟨_,a,ha,e⟩
  exact L.fresh k hk i ((active L k i).mpr change) a ha (e.trans (takes L k i))

/-- No encounter at the new time contributes off the diagonal.
The previous diagonal, in contrast, must be restored. -/
theorem board_update {g : Gate Wire} (fix : g.q = .ident)
    (px : Perfect (W.x (k+1))) (takes' : ∀ j, W.x k (g.p j) = W.x (k+1) j) :
    update (board W k) g = board W (k+1) := by
  funext i j
  apply propext
  simp only [update,fix,Perm.id_app]
  change (i ≠ j ∧ (i = g.p j ∨ board W k i (g.p j))) ↔ _
  constructor
  · rintro ⟨ne,eq | ⟨_,a,ha,e⟩⟩
    · exact ⟨ne,k,by omega,(congrArg (W.x k) eq).trans (takes' j)⟩
    · exact ⟨ne,a,by omega,e.trans (takes' j)⟩
  · rintro ⟨ne,a,ha,e⟩
    have h : a ≠ k+1 := by
      intro he
      rw [he] at e
      exact ne (px.1 _ _ e)
    refine ⟨ne,?_⟩
    by_cases same : i = g.p j
    · exact .inl same
    exact .inr ⟨same,a,by omega,e.trans (takes' j).symm⟩

theorem gate_update (L : Legal W t) (k : Nat) :
    update (board W k) (gate L k) = board W (k+1) := by
  exact board_update rfl (L.permutations _) (takes L k)

/-- Both the empty-row and the empty-column requirements are accounted for. -/
theorem fresh_iff (L : Legal W t) (k : Nat) (i : Wire) :
    Fresh (board W k) i ↔ ∀ a, a < k → ¬moves W a i := by
  constructor
  · intro hi
    have same (a : Nat) (ha : a ≤ k) : W.x a i = W.x k i := by
      obtain ⟨j,e⟩ := (L.permutations k).2 (W.x a i)
      have ij : i = j := by
        exact byContradiction fun ne => (hi j).1 ⟨ne,a,ha,e.symm⟩
      exact e.symm.trans (congrArg (W.x k) ij.symm)
    intro a ha moved
    exact moved ((same a (by omega)).trans (same _ ha).symm)
  · intro quiet
    have same (a : Nat) (ha : a ≤ k) : W.x a i = W.x 0 i := by
      induction a with
      | zero => rfl
      | succ a ih =>
        have no : W.x a i = W.x (a+1) i := byContradiction (quiet a ha)
        exact no.symm.trans (ih (by omega))
    intro j
    constructor
    · rintro ⟨ne,a,ha,e⟩
      exact ne ((L.permutations k).1 _ _
        (((same k (Nat.le_refl _)).trans (same a ha).symm).trans e))
    · rintro ⟨ne,a,ha,e⟩
      exact ne ((L.permutations a).1 _ _
        ((e.trans (same k (Nat.le_refl _))).trans (same a ha).symm))

theorem suffix (L : Legal W t) (k n : Nat) (hk : k+n ≤ W.len) :
    success (board W k) (segment (moves W) k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    rw [segment,success]
    exact ⟨gate L k,gate_allowed L (by omega),gate_legal L (by omega),
      by rw [gate_update]; exact ih _ (by omega)⟩

theorem route (L : Legal W t) :
    success empty (segment (moves W) 0 W.len) := by
  rw [← initial L]
  exact suffix L _ _ (by omega)

/-! ## Rewiring at gate boundaries -/

/-- At each boundary, R maps new wire numbers to old wire numbers.
A reassignment of couples to wires is permitted inside a gate.
No stability of the order on active wires is required. -/
structure Placement (S T : Sets) (R : Nat → Perm Wire) (n : Nat) : Prop where
  acts : ∀ k, k < n → ∀ i, T k i ↔ S k (R k i)
  idle : ∀ k, k < n → ∀ i, ¬T k i → R (k+1) i = R k i

def reindex (B : Mat Wire) (r : Perm Wire) : Mat Wire :=
  fun i j => B (r i) (r j)

/-- The inputs use r, and the outputs use s. -/
def rewire (g : Gate Wire) (r s : Perm Wire) : Gate Wire :=
  ⟨r.inv.comp (g.p.comp r), r.inv.comp (g.q.comp s)⟩

theorem rewire_supported (g : Gate Wire) (r s : Perm Wire) (i : Wire) :
    (rewire g r s).p i ≠ i ↔ g.p (r i) ≠ r i := by
  constructor
  · intro ne eq
    exact ne (by simp only [rewire,Perm.comp_app,eq,Perm.inv_app])
  · intro ne eq
    have e := congrArg r.f eq
    exact ne (by simpa only [rewire,Perm.comp_app,Perm.app_inv] using e)

theorem rewire_allowed {A C : Domain 9} {g : Gate Wire} {r s : Perm Wire}
    (acts : ∀ i, C i ↔ A (r i)) (idle : ∀ i, ¬C i → s i = r i)
    (ha : Allowed A g) : Allowed C (rewire g r s) := by
  refine ⟨?_,fun i => (acts i).trans ((ha.support _).trans
    (rewire_supported g r s i).symm),?_,?_⟩
  · obtain ⟨i,hi⟩ := ha.nonempty
    exact ⟨r.inv i,(acts _).mpr (by rwa [Perm.app_inv])⟩
  · intro i j hi hj
    have path := ha.one _ _ ((acts _).mp hi) ((acts _).mp hj)
    have path' := path.rename (g := g) r.inv
    rw [Perm.inv_app,Perm.inv_app] at path'
    exact path'
  · intro i hi
    have fix := ha.outputs (r i) fun hit => hi ((acts i).mpr hit)
    simp only [rewire,Perm.comp_app,idle i hi,fix,Perm.inv_app]

theorem rewire_legal {B : Mat Wire} {g : Gate Wire}
    (hl : legal B g) (r s : Perm Wire) : legal (reindex B r) (rewire g r s) := by
  intro i ne cell
  apply hl (r i) ((rewire_supported g r s i).mp ne)
  simpa only [reindex,rewire,Perm.comp_app,Perm.app_inv] using cell

theorem rewire_update (B : Mat Wire) (g : Gate Wire) (r s : Perm Wire) :
    update (reindex B r) (rewire g r s) = reindex (update B g) s := by
  have same (p : Perm Wire) (x y : Wire) : p x = p y ↔ x = y :=
    ⟨fun e => p.inj e,congrArg p.f⟩
  funext i j
  simp only [update,reindex,rewire,Perm.comp_app,Perm.app_inv,same,Ne]

variable {S T : Sets} {R : Nat → Perm Wire} {n : Nat}

theorem Placement.inverse (p : Placement S T R n) :
    Placement T S (fun a => (R a).inv) n := by
  constructor
  · intro a ha i
    simpa only [Perm.app_inv] using (p.acts a ha ((R a).inv i)).symm
  · intro a ha i hi
    apply (R (a+1)).inj
    have quiet : ¬T a ((R a).inv i) := fun hit =>
      hi (by simpa only [Perm.app_inv] using (p.acts a ha _).mp hit)
    rw [Perm.app_inv,p.idle a ha _ quiet,Perm.app_inv]

theorem Placement.suffix (p : Placement S T R n) (a d : Nat) (endAt : a+d ≤ n)
    {B : Mat Wire} (hs : success B (segment S a d)) :
    success (reindex B (R a)) (segment T a d) := by
  induction d generalizing a B with
  | zero => trivial
  | succ d ih =>
    rw [segment,success] at hs ⊢
    obtain ⟨g,ha,hl,rest⟩ := hs
    have lt : a < n := by omega
    exact ⟨rewire g (R a) (R (a+1)),rewire_allowed (p.acts a lt) (p.idle a lt) ha,
      rewire_legal hl _ _,by rw [rewire_update]; exact ih _ (by omega) rest⟩

theorem Placement.routes (p : Placement S T R n) :
    success empty (segment S 0 n) ↔ success empty (segment T 0 n) :=
  ⟨fun hs => p.suffix _ _ (by omega) hs,
   fun hs => p.inverse.suffix _ _ (by omega) hs⟩

/-- At every boundary the h vectors are exactly equal after renaming.
Even on a partial query D, the omission term ignores all changed ports,
while the inclusion term is nonzero only when D already contains them all. -/
theorem Placement.filter (p : Placement S T R n) (a : Nat) (le : a ≤ n)
    (D : Domain 9) : h T a (fun i => D (R a i)) = h S a D := by
  induction a generalizing D with
  | zero => rfl
  | succ a ih =>
    have tail := ih (by omega)
    have atOut (i) : T a i ↔ S a (R (a+1) i) := by
      constructor
      · intro hi
        apply byContradiction
        intro outside
        have fixed := p.inverse.idle a le _ outside
        rw [Perm.inv_app] at fixed
        have eq := congrArg (R a).f fixed
        rw [Perm.app_inv] at eq
        exact outside (eq ▸ (p.acts a le i).mp hi)
      · intro hi
        apply byContradiction
        intro outside
        rw [p.idle a le i outside] at hi
        exact outside ((p.acts a le i).mpr hi)
    have omitEq : avoid (fun i => D (R (a+1) i)) (T a) =
        (fun i => avoid D (S a) (R a i)) := by
      funext i
      simp only [avoid]
      rw [← p.acts a le]
      by_cases hi : T a i
      · simp [hi]
      · rw [p.idle a le i hi]
    have inEq : includes (fun i => D (R (a+1) i)) (T a) ↔ includes D (S a) := by
      constructor
      · intro incl j hj
        have hit := incl ((R (a+1)).inv j) ((atOut _).mpr (by rwa [Perm.app_inv]))
        simpa only [Perm.app_inv] using hit
      · exact fun incl i hi => incl _ ((atOut i).mp hi)
    rw [h,h,omitEq,tail]
    by_cases yes : includes D (S a)
    · rw [if_pos yes,if_pos (inEq.mpr yes)]
      have same : (fun i => D (R (a+1) i)) = (fun i => D (R a i)) := by
        funext i
        by_cases hi : T a i
        · exact propext (iff_of_true (yes _ ((atOut i).mp hi)) (yes _ ((p.acts a le i).mp hi)))
        · rw [p.idle a le i hi]
      rw [same,tail]
    · rw [if_neg yes,if_neg (fun q => yes (inEq.mp q))]

def full : Domain 9 := fun _ => True

def cost (S : Sets) (n t : Nat) : Prop :=
  Enumerates (fun p : Wire × Nat => p.2 < n ∧ S p.2 p.1) t

theorem Placement.score (p : Placement S T R n) : h T n full = h S n full :=
  p.filter n (Nat.le_refl _) full

theorem Placement.cost (p : Placement S T R n) (hc : cost S n t) : cost T n t := by
  let f : Wire × Nat → Wire × Nat := fun x => ((R x.2).inv x.1,x.2)
  let g : Wire × Nat → Wire × Nat := fun x => (R x.2 x.1,x.2)
  have rev (x) : g (f x) = x := Prod.ext ((R x.2).app_inv _) rfl
  have rev' (x) : f (g x) = x := Prod.ext ((R x.2).inv_app _) rfl
  obtain ⟨e,good,one,all⟩ := hc
  refine ⟨fun i => f (e i),fun i => ⟨(good i).1,?_⟩,?_,?_⟩
  · exact (p.inverse.acts _ (good i).1 _).mp (good i).2
  · intro i j eq
    exact one i j ((rev _).symm.trans ((congrArg g eq).trans (rev _)))
  · rintro x ⟨lt,hit⟩
    obtain ⟨i,hi⟩ := all (g x) ⟨lt,(p.acts _ lt _).mp hit⟩
    exact ⟨i,(congrArg f hi).trans (rev' _)⟩

/-! ## Adjacent disjoint gates -/

private theorem commute_perm (p q : Perm Wire)
    (d : ∀ i, p i = i ∨ q i = i) (i : Wire) : p (q i) = q (p i) := by
  by_cases h : p i = i
  · rw [h]
    rcases d (q i) with e | e
    · exact e
    · rw [q.inj e,h]
  · have e := (d i).resolve_left h
    rw [e,(d (p i)).resolve_left (fun r => h (p.inj r))]

theorem commute_update {g f : Gate Wire} {B : Mat Wire} (hc : clear B)
    (sep : Apart g f) (hg : legal B g) (hf : legal B f) :
    update (update B g) f = update (update B f) g := by
  have gf : [g,f].Pairwise Apart := by simp [sep]
  have fg : [f,g].Pairwise Apart := by
    have se : Apart f g := fun i => (sep i).symm
    simp [se]
  have old := defer_marks B [g,f] hc gf (by simp [hg,hf])
  have new := defer_marks B [f,g] hc fg (by simp [hg,hf])
  have mask : combined [g,f] = combined [f,g] := by
    funext i j
    simp [combined,or_comm]
  have raw : pull (pull B g) f = pull (pull B f) g := by
    have rwEq := commute_perm g.q f.q (fun i => (sep i).imp And.right And.right)
    have clEq := commute_perm (g.p.comp g.q) (f.p.comp f.q)
      (fun i => (sep i).imp (fun e => by rw [Perm.comp_app,e.2,e.1])
                             (fun e => by rw [Perm.comp_app,e.2,e.1]))
    funext i j
    exact (congrArg (fun a => B a ((g.p.comp g.q) ((f.p.comp f.q) j))) (rwEq i)).trans
      (congrArg (B (f.q (g.q i))) (clEq j))
  simp only [List.foldl_cons,List.foldl_nil] at old new
  rw [old,new,mask,raw]

def disjoint (A C : Domain 9) := ∀ i, A i → ¬C i

theorem disjoint.symm {A C : Domain 9} (d : disjoint A C) : disjoint C A :=
  fun i hi hit => d i hit hi

theorem swap {A C : Domain 9} {B : Mat Wire} {L : Plan Wire}
    (hc : clear B) (d : disjoint A C) (hs : success B (A :: C :: L)) :
    success B (C :: A :: L) := by
  obtain ⟨g,ag,lg,f,af,lf,tail⟩ := hs
  have sep := ag.apart af d
  have hf := (legal_unchanged B sep).mp lf
  refine ⟨f,af,hf,g,ag,(legal_unchanged B (af.apart ag d.symm)).mpr lg,?_⟩
  rwa [← commute_update hc sep lg hf]

/-- Generated solely by swapping adjacent disjoint gates. -/
inductive Shuffle : Plan Wire → Plan Wire → Prop where
  | refl (L) : Shuffle L L
  | swap {A C} (d : disjoint A C) (L) : Shuffle (A :: C :: L) (C :: A :: L)
  | cons (A) {L M} (s : Shuffle L M) : Shuffle (A :: L) (A :: M)
  | trans {L M N} (s : Shuffle L M) (u : Shuffle M N) : Shuffle L N

variable {L M : Plan Wire}

theorem Shuffle.route (s : Shuffle L M) {B : Mat Wire}
    (hc : clear B) (hs : success B L) : success B M := by
  induction s generalizing B with
  | refl => exact hs
  | swap d => exact Trace.swap hc d hs
  | cons A _ ih =>
    obtain ⟨g,ha,hl,rest⟩ := hs
    exact ⟨g,ha,hl,ih (clear_update _ _) rest⟩
  | trans _ _ ih ij => exact ij hc (ih hc hs)

theorem Shuffle.perm (s : Shuffle L M) : L.Perm M := by
  induction s with
  | refl => exact .refl _
  | swap => exact .swap _ _ _
  | cons A _ ih => exact .cons A ih
  | trans _ _ ih ij => exact .trans ih ij

theorem Shuffle.before (s : Shuffle L M) (A : Plan Wire) : Shuffle (A ++ L) (A ++ M) := by
  induction A with
  | nil => exact s
  | cons a A ih => exact .cons a ih

theorem Shuffle.after (s : Shuffle L M) (A : Plan Wire) : Shuffle (L ++ A) (M ++ A) := by
  induction s with
  | refl => exact .refl _
  | swap d => exact .swap d _
  | cons a _ ih => exact .cons a ih
  | trans _ _ ih ij => exact .trans ih ij

theorem bubble (a : Domain 9) (L : Plan Wire) (d : ∀ b ∈ L, disjoint a b) :
    Shuffle (L ++ [a]) (a :: L) := by
  induction L with
  | nil => exact .refl _
  | cons b L ih =>
    obtain ⟨ab,rest⟩ := List.forall_mem_cons.mp d
    exact .trans (.cons b (ih rest)) (.swap ab.symm _)

def hits (x : Domain 9) (B : Plan Wire) := ∃ b ∈ B, ∃ i, x i ∧ b i

/-- The second argument holds exactly the final layer. Each gate in
a noninitial layer touches some gate of the immediately preceding layer. -/
inductive Layered : Plan Wire → Plan Wire → Prop where
  | nil : Layered [] []
  | add {A B C} (prev : Layered A B) (used : C ≠ []) (pairwise : C.Pairwise disjoint)
      (meets : ∀ c ∈ C, B = [] ∨ hits c B) : Layered (A ++ C) C

theorem misses {x : Domain 9} {B : Plan Wire} (off : ¬hits x B) :
    ∀ b ∈ B, disjoint x b := fun b hb i hi he => off ⟨b,hb,i,hi,he⟩

/-- Insert a gate after a layered prefix. While it is independent of
the last layer we move it left, either into that layer or beyond it.
The subset conclusion keeps older contacts valid on the return. -/
theorem Layered.extend {A B : Plan Wire} (prev : Layered A B) (x : Domain 9) :
    ∃ A' B', Shuffle (A ++ [x]) A' ∧ Layered A' B' ∧
      (¬hits x B → ∀ b ∈ B, b ∈ B') := by
  induction prev with
  | nil =>
    exact ⟨[x],[x],.refl _,.add .nil (by simp) (by simp) (by simp),by simp⟩
  | @add A B C prev used pw meets ih =>
    by_cases hx : hits x C
    · exact ⟨_,[x],.refl _,.add (.add prev used pw meets) (by simp) (by simp)
        (by simp [hx]),fun nh => (nh hx).elim⟩
    have move := (bubble x C (misses hx)).before A
    rw [List.append_assoc]
    by_cases hy : B = [] ∨ hits x B
    · exact ⟨_,x :: C,move,.add prev (by simp) (List.pairwise_cons.mpr ⟨misses hx,pw⟩)
        (List.forall_mem_cons.mpr ⟨hy,meets⟩),fun _ b hb => List.mem_cons_of_mem x hb⟩
    obtain ⟨A',B',sh,new,keep⟩ := ih
    have incl := keep (fun hit => hy (.inr hit))
    have touch (c) (hc : c ∈ C) : B' = [] ∨ hits c B' := by
      obtain ⟨b,hb,overlap⟩ := (meets c hc).resolve_left (fun nil => hy (.inl nil))
      exact .inr ⟨b,incl _ hb,overlap⟩
    have move' := sh.after C
    rw [List.append_assoc,List.singleton_append] at move'
    exact ⟨_,C,move.trans move',.add new used pw touch,fun _ _ hb => hb⟩

theorem layer (L : Plan Wire) : ∃ A B, Shuffle L A ∧ Layered A B := by
  rw [← List.reverse_reverse L]
  generalize L.reverse = M
  induction M with
  | nil => exact ⟨[],[],.refl _,.nil⟩
  | cons x M ih =>
    rw [List.reverse_cons]
    obtain ⟨A,B,s,h⟩ := ih
    obtain ⟨A',B',sh,new,_⟩ := h.extend x
    exact ⟨A',B',(s.after [x]).trans sh,new⟩

/-! ## Transport the exact timing and participation counts -/

def events (L : Plan Wire) (j : Nat) : Domain 9 := L[j]?.getD full

theorem seg_length (S : Sets) (k n : Nat) : (segment S k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [segment,List.length_cons,ih]

theorem seg_val (S : Sets) (k n j : Nat) (hj : j < n) :
    events (segment S k n) j = S (k+j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have e := ih (k+1) j (by omega)
      rw [show k+1+j = k+(j+1) by omega] at e
      exact e

theorem seg_at (L : Plan Wire) : segment (events L) 0 L.length = L := by
  apply List.ext_getElem
  · exact seg_length _ _ _
  · intro j h1 h2
    have e := seg_val (events L) 0 L.length j h2
    simpa only [events,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,
      Nat.zero_add,Option.getD_some] using e

/-- All times are permuted, even when a gate support occurs more than once. -/
theorem Shuffle.indices (s : Shuffle L M) :
    ∃ p : Perm Nat, (∀ j, j < L.length ↔ p j < M.length) ∧
      ∀ j, events M (p j) = events L j := by
  induction s with
  | refl => exact ⟨.ident,fun _ => .rfl,fun _ => rfl⟩
  | swap d tail =>
    let f : Nat → Nat | 0 => 1 | 1 => 0 | n+2 => n+2
    have invol (i) : f (f i) = i := by cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    refine ⟨⟨f,f,invol,invol⟩,?_,?_⟩
    · intro i
      simp only [List.length_cons]
      change i < _ ↔ f i < _
      cases i with
      | zero => simp [f]
      | succ i => cases i <;> simp [f]
    · intro i
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  | cons a _ ih =>
    obtain ⟨p,lt,e⟩ := ih
    let f (p : Perm Nat) : Nat → Nat | 0 => 0 | i+1 => p i+1
    refine ⟨⟨f p,f p.inv,?_,?_⟩,?_,?_⟩
    · intro i; cases i <;> simp [f]
    · intro i; cases i <;> simp [f]
    · intro i
      change i < _ ↔ f p i < _
      cases i <;> simp [f,lt]
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact e i
  | trans _ _ ih ij =>
    obtain ⟨p,lt,e⟩ := ih
    obtain ⟨q,lt',e'⟩ := ij
    exact ⟨q.comp p,fun i => (lt i).trans (lt' _),fun i => (e' _).trans (e i)⟩

theorem Shuffle.cost {n : Nat} (s : Shuffle (segment S 0 n) (segment T 0 n))
    (ec : cost S n t) : cost T n t := by
  obtain ⟨p,lt,e⟩ := s.indices
  simp only [seg_length] at lt
  have same (j) (hj : j < n) : T (p j) = S j := by
    have u := e j
    rwa [seg_val T 0 n _ ((lt j).mp hj),seg_val S 0 n _ hj,Nat.zero_add,Nat.zero_add] at u
  obtain ⟨b,good,one,all⟩ := ec
  refine ⟨fun i => ((b i).1,p (b i).2),fun i => ⟨(lt _).mp (good i).1,?_⟩,?_,?_⟩
  · change T (p (b i).2) (b i).1
    rw [same _ (good i).1]
    exact (good i).2
  · intro i j eq
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    exact one i j (Prod.ext fst (p.inj snd))
  · rintro ⟨i,j⟩ ⟨hj,hit⟩
    have pre := (lt (p.inv j)).mpr (by rwa [Perm.app_inv])
    have hit' : S (p.inv j) i := by
      rw [← same _ pre,Perm.app_inv]
      exact hit
    obtain ⟨a,ha⟩ := all (i,p.inv j) ⟨pre,hit'⟩
    exact ⟨a,by simp [ha]⟩

private def advance (v : Domain 9 → Nat) (A : Domain 9) (D : Domain 9) :=
  v (avoid D A) + if includes D A then v D else 0

private theorem advance_comm {A C : Domain 9} (d : disjoint A C) (v : Domain 9 → Nat) :
    advance (advance v A) C = advance (advance v C) A := by
  funext D
  have drop : avoid (avoid D C) A = avoid (avoid D A) C := by
    funext i
    simp only [avoid,and_assoc,and_left_comm,and_comm]
  have keep (X Y : Domain 9) (sep : disjoint X Y) : includes (avoid D Y) X ↔ includes D X :=
    ⟨fun h i hi => (h i hi).1,fun h i hi => ⟨h i hi,sep i hi⟩⟩
  simp only [advance,drop,keep A C d,keep C A d.symm]
  by_cases ha : includes D A <;> by_cases hc : includes D C <;>
    simp only [ha,hc,if_true,if_false] <;> omega

private theorem folded (S : Sets) (a d : Nat) :
    (segment S a d).foldl advance (h S a) = h S (a+d) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have step : advance (h S a) (S a) = h S (a+1) := by
      funext D
      rw [h]
      rfl
    rw [segment,List.foldl_cons,step,ih,show a+1+d = a+(d+1) by omega]

private theorem Shuffle.fold (s : Shuffle L M) (v : Domain 9 → Nat) :
    L.foldl advance v = M.foldl advance v := by
  induction s generalizing v with
  | refl => rfl
  | swap d => simp only [List.foldl_cons,advance_comm d]
  | cons _ _ ih => exact ih _
  | trans _ _ ih ij => exact (ih _).trans (ij _)

theorem Shuffle.filter (s : Shuffle (segment S 0 n) (segment T 0 n)) :
    h S n = h T n := by
  have e := s.fold (h S 0)
  have base : h S 0 = h T 0 := rfl
  rw [folded,base,folded,Nat.zero_add] at e
  exact e

/-! ## Reconstruct an actual layered walk -/

/-- A routing that always leaves men on their input ports. This stronger
invariant is needed only while constructing a layered Legal walk. -/
def straight (B : Mat Wire) : Plan Wire → Prop
  | [] => True
  | A :: rest => ∃ g, Allowed A g ∧ legal B g ∧ g.q = .ident ∧ straight (update B g) rest

theorem straight_suffix (L : Legal W t) (k n : Nat) (hk : k+n ≤ W.len) :
    straight (board W k) (segment (moves W) k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    rw [segment,straight]
    exact ⟨gate L k,gate_allowed L (by omega),gate_legal L (by omega),rfl,
      by rw [gate_update]; exact ih _ (by omega)⟩

theorem Shuffle.straighten (s : Shuffle L M) {B : Mat Wire}
    (hc : clear B) (hs : straight B L) : straight B M := by
  induction s generalizing B with
  | refl => exact hs
  | swap d =>
    obtain ⟨g,ag,lg,qg,f,af,lf,qf,tail⟩ := hs
    have sep := ag.apart af d
    have hf := (legal_unchanged B sep).mp lf
    refine ⟨f,af,hf,qf,g,ag,(legal_unchanged B (af.apart ag d.symm)).mpr lg,qg,?_⟩
    rwa [← commute_update hc sep lg hf]
  | cons A _ ih =>
    obtain ⟨g,ha,hl,q,rest⟩ := hs
    exact ⟨g,ha,hl,q,ih (clear_update _ _) rest⟩
  | trans _ _ ih ij => exact ij hc (ih hc hs)

theorem cycle {A : Domain 9} {g : Gate Wire} (ha : Allowed A g)
    {x : Matching 9} (px : Perfect x) : SingleCycle x (fun i => x (g.p i)) := by
  have closed (i) (hi : A i) : A (g.p i) :=
    (ha.support _).mpr fun eq => (ha.support _).mp hi (g.p.inj eq)
  obtain ⟨m,hm,up,f,inA,one,step⟩ :=
    MarriageChain.loop g.p.f A ha.nonempty closed (fun i => (ha.support i).mp)
  let a : Fin m := ⟨0,by omega⟩
  have stays {u v} (path : Port.Path g.p u v) : (∃ j, f j = u) → ∃ j, f j = v := by
    induction path with
    | refl => exact id
    | step =>
      rintro ⟨i,rfl⟩
      exact ⟨_,(step i).symm⟩
    | trans _ _ ih ij => exact fun e => ij (ih e)
  refine ⟨m,hm,up,f,one,fun i => congrArg x (step i),?_⟩
  intro i
  constructor
  · intro ne
    have hi := (ha.support _).mpr fun eq => ne (congrArg x eq.symm)
    exact stays (ha.one _ _ (inA a) hi) ⟨_,rfl⟩
  · rintro ⟨j,rfl⟩ eq
    exact (ha.support _).mp (inA j) (px.1 _ _ eq.symm)

/-- Invariants for a partial realization. -/
structure Built (S : Sets) (k : Nat) (W : Walk) : Prop where
  len : W.len = k
  start : W.x 0 = id
  constant : ∀ j, k ≤ j → W.x j = W.x k
  perms : ∀ j, Perfect (W.x j)
  cycles : ∀ j, j < k → SingleCycle (W.x j) (W.x (j+1))
  supports : ∀ j, j < k → moves W j = S j
  fresh : ∀ j, j < k → ∀ i, moves W j i → ∀ a, a ≤ j → W.x a i ≠ W.x (j+1) i

theorem Built.grow (p : Built S k W) {g : Gate Wire} (ha : Allowed (S k) g)
    (hl : legal (board W k) g) (hq : g.q = .ident) :
    ∃ V, Built S (k+1) V ∧ update (board W k) g = board V (k+1) := by
  let y := fun i => W.x k (g.p i)
  let V : Walk := ⟨k+1,fun j => if j ≤ k then W.x j else y⟩
  have old (j) (hj : j ≤ k) : V.x j = W.x j := if_pos hj
  have new (j) (hj : k < j) : V.x j = y := if_neg (by omega)
  have atNew := new (k+1) (by omega)
  have py : Perfect y := by
    constructor
    · intro i j e
      exact g.p.inj ((p.perms k).1 _ _ e)
    · intro w
      obtain ⟨i,hi⟩ := (p.perms k).2 w
      exact ⟨g.p.inv i,(congrArg (W.x k) (g.p.app_inv i)).trans hi⟩
  have curr : board V k = board W k := by
    funext i j
    apply propext
    constructor
    · rintro ⟨ne,a,ha,e⟩
      exact ⟨ne,a,ha,by rwa [old a ha,old k (by omega)] at e⟩
    · rintro ⟨ne,a,ha,e⟩
      exact ⟨ne,a,ha,by rwa [old a ha,old k (by omega)]⟩
  have same (j) (hj : j < k) : moves V j = moves W j := by
    funext i
    unfold moves
    rw [old j (by omega),old (j+1) hj]
  have hit (i) : moves V k i ↔ g.p i ≠ i := by
    unfold moves
    rw [old k (by omega),atNew]
    exact ⟨fun ne eq => ne (congrArg (W.x k) eq.symm),
      fun ne eq => ne ((p.perms k).1 _ _ eq.symm)⟩
  refine ⟨V,⟨rfl,(old _ (Nat.zero_le _)).trans p.start,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun j hj => (new j hj).trans atNew.symm
  · intro j
    rcases (show j ≤ k ∨ k < j by omega) with hj | hj
    · rw [old j hj]
      exact p.perms _
    · rw [new j hj]
      exact py
  · intro j hj
    by_cases e : j = k
    · subst j
      rw [old _ (by omega),atNew]
      exact cycle ha (p.perms _)
    · rw [old j (by omega),old (j+1) (by omega)]
      exact p.cycles _ (by omega)
  · intro j hj
    by_cases e : j = k
    · subst j
      exact funext fun i => propext ((hit i).trans (ha.support i).symm)
    · exact (same j (by omega)).trans (p.supports j (by omega))
  · intro j hj i mv a bound
    rw [old a (by omega)]
    by_cases e : j = k
    · subst j
      rw [atNew]
      have ne := (hit i).mp mv
      exact fun eq => hl i ne ⟨Ne.symm ne,a,bound,eq⟩
    · rw [old (j+1) (by omega)]
      rw [same j (by omega)] at mv
      exact p.fresh j (by omega) i mv a bound
  · rw [← curr]
    apply board_update hq
    · rw [atNew]
      exact py
    · intro j
      rw [old k (by omega),atNew]

theorem Built.finish (p : Built S k W) (d : Nat)
    (hs : straight (board W k) (segment S k d)) : ∃ V, Built S (k+d) V := by
  induction d generalizing W k with
  | zero => exact ⟨W,p⟩
  | succ d ih =>
    rw [segment,straight] at hs
    obtain ⟨g,ha,hl,hq,rest⟩ := hs
    obtain ⟨V,hv,e⟩ := p.grow ha hl hq
    rw [e] at rest
    rw [show k+d.succ = k+1+d by omega]
    exact ih hv rest

theorem realize_straight (hs : straight empty (segment S 0 n))
    (ec : cost S n t) (lim : t ≤ 72) :
    ∃ V, Legal V t ∧ V.len = n ∧ ∀ j, j < n → moves V j = S j := by
  let Z : Walk := ⟨0,fun _ => id⟩
  have z : Built S 0 Z :=
    ⟨rfl,rfl,fun _ _ => rfl,fun _ => ⟨fun _ _ e => e,fun i => ⟨i,rfl⟩⟩,
      fun _ h => by omega,fun _ h => by omega,fun _ h => by omega⟩
  have init : board Z 0 = empty := by
    funext i j
    apply propext
    refine ⟨?_,False.elim⟩
    rintro ⟨ne,a,_,e⟩
    exact ne e
  rw [← init] at hs
  obtain ⟨V,hv⟩ := z.finish n hs
  rw [Nat.zero_add] at hv
  have econ : Enumerates (incidence V) t := by
    have iden : incidence V = fun p => p.2 < n ∧ S p.2 p.1 := by
      funext p
      unfold incidence
      rw [hv.len]
      by_cases lt : p.2 < n
      · rw [hv.supports _ lt]
      · simp [lt]
    rw [iden]
    exact ec
  have cy : ∀ j, j < V.len → SingleCycle (V.x j) (V.x (j+1)) := by
    rw [hv.len]
    exact hv.cycles
  exact ⟨V,⟨hv.start,by rw [hv.len]; exact hv.constant,
    hv.perms,cy,by rw [hv.len]; exact hv.fresh,
    econ,length_bound econ cy,lim⟩,hv.len,hv.supports⟩

theorem segment_congr (S T : Sets) (k n : Nat)
    (eq : ∀ j, k ≤ j → j < k+n → S j = T j) :
    segment S k n = segment T k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,eq k (by omega) (by omega),ih _ (fun j hj bound =>
      eq j (by omega) (by omega))]

/-- Every legal walk admits a legal walk in layer order. In particular
one can apply the prefix lemmas for actual legal walks after this change.
The cost, length and the entire terminal h-vector are unchanged. -/
theorem layered_walk (hw : Legal W t) :
    ∃ V B, Legal V t ∧ V.len = W.len ∧
      Shuffle (segment (moves W) 0 W.len) (segment (moves V) 0 V.len) ∧
      Layered (segment (moves V) 0 V.len) B ∧
      h (moves V) V.len = h (moves W) W.len ∧ score V = score W := by
  obtain ⟨A,B,sh,layered⟩ := layer (segment (moves W) 0 W.len)
  have len : A.length = W.len := sh.perm.length_eq.symm.trans (seg_length _ _ _)
  have arr : segment (events A) 0 W.len = A := len ▸ seg_at A
  have hs : straight empty (segment (moves W) 0 W.len) := by
    rw [← initial hw]
    exact straight_suffix hw _ _ (by omega)
  have ec : cost (moves W) W.len t := hw.exactCost
  have ord : Shuffle (segment (moves W) 0 W.len) (segment (events A) 0 W.len) := by
    rwa [arr]
  obtain ⟨V,hv,lv,same⟩ := realize_straight
    (ord.straighten (fun _ => id) hs) (ord.cost ec) hw.ceiling
  have eq : segment (moves V) 0 W.len = A :=
    (segment_congr _ _ _ _ (fun j _ hj => same j (by omega))).trans arr
  have sw : Shuffle (segment (moves W) 0 W.len) (segment (moves V) 0 W.len) := by
    rwa [eq]
  have fe : h (moves V) V.len = h (moves W) W.len := by
    rw [lv]
    exact sw.filter.symm
  exact ⟨V,B,hv,lv,by rwa [lv],by rwa [lv,eq],fe,congrFun fe full⟩

/-! ## Wire counts suffice

Number gates from one, with source zero denoting the initial untouched wires.
Each wire entering gate k has a previous source. Count the incoming wires
separately for every such source. Also count the wires remaining at the final
boundary by source. These data are enough, without ordering parallel wires.
-/

def source (S : Sets) : Nat → Wire → Nat
  | 0 => fun _ => 0
  | k+1 => fun i => if S k i then k+1 else source S k i

theorem source_le (S : Sets) (k : Nat) (i : Wire) : source S k i ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [source]
    split <;> omega

theorem source_top (S : Sets) (k : Nat) (i : Wire) :
    source S (k+1) i = k+1 ↔ S k i := by
  have le := source_le S k i
  simp only [source]
  split <;> simp_all <;> omega

def EqualBuckets (A B : Domain 9) (u v : Wire → Nat) : Prop :=
  ∀ a, ∃ c, Enumerates (fun i => A i ∧ u i = a) c ∧
            Enumerates (fun i => B i ∧ v i = a) c

structure Bundles (S T : Sets) (n : Nat) : Prop where
  incoming : ∀ k, k < n → EqualBuckets (T k) (S k) (source T k) (source S k)
  remaining : EqualBuckets full full (source T n) (source S n)

private def asPerm (f : Wire → Wire) (one : ∀ i j, f i = f j → i = j) : Perm Wire :=
  let b := fun i => choose (onto_of_one one i)
  let inv : ∀ j, f (b j) = j := fun j => choose_spec (onto_of_one one j)
  ⟨f,b,fun _ => one _ _ (inv _),inv⟩

private theorem bucket_inj {A B : Domain 9} {c : Nat}
    (ca : Enumerates A c) (cb : Enumerates B c) :
    ∃ f : Wire → Wire, (∀ i, A i → B (f i)) ∧
      ∀ i j, A i → A j → f i = f j → i = j := by
  obtain ⟨a,_,_,all⟩ := ca
  obtain ⟨b,ok,one,_⟩ := cb
  let f := fun i => if h : A i then b (choose (all i h)) else i
  refine ⟨f,?_,?_⟩
  · intro i hi
    simp only [f,dif_pos hi]
    exact ok _
  · intro i j hi hj e
    simp only [f,dif_pos hi,dif_pos hj] at e
    exact (choose_spec (all i hi)).symm.trans
      ((congrArg a (one _ _ e)).trans (choose_spec (all j hj)))

theorem EqualBuckets.matching {A B : Domain 9} {u v : Wire → Nat}
    (eq : EqualBuckets A B u v) :
    ∃ f : Wire → Wire, (∀ i, A i → B (f i) ∧ v (f i) = u i) ∧
      ∀ i j, A i → A j → f i = f j → i = j := by
  have per (a : Nat) : ∃ f : Wire → Wire,
      (∀ i, A i ∧ u i = a → B (f i) ∧ v (f i) = a) ∧
      ∀ i j, A i ∧ u i = a → A j ∧ u j = a → f i = f j → i = j := by
    obtain ⟨_,ca,cb⟩ := eq a
    exact bucket_inj ca cb
  let f := fun i => choose (per (u i)) i
  have ok (i) (hi : A i) : B (f i) ∧ v (f i) = u i :=
    (choose_spec (per _)).1 i ⟨hi,rfl⟩
  refine ⟨f,ok,?_⟩
  intro i j hi hj e
  have same := (ok i hi).2.symm.trans ((congrArg v e).trans (ok j hj).2)
  unfold f at e
  rw [same] at e
  exact (choose_spec (per _)).2 _ _ ⟨hi,same⟩ ⟨hj,rfl⟩ e

def Aligned (S T : Sets) (k : Nat) (r : Perm Wire) :=
  ∀ i, source S k (r i) = source T k i

/-- Work backward from any allowed matching of the output wires. An
untouched wire keeps its assignment. Incoming wires at the current gate
can be independently matched inside each bundle. -/
theorem lift_one {s : Perm Wire} (after : Aligned S T (k+1) s)
    (eq : EqualBuckets (T k) (S k) (source T k) (source S k)) :
    ∃ r : Perm Wire, Aligned S T k r ∧ (∀ i, T k i ↔ S k (r i)) ∧
      ∀ i, ¬T k i → s i = r i := by
  obtain ⟨f,good,one⟩ := eq.matching
  have act (i) : S k (s i) ↔ T k i := by
    rw [← source_top S,← source_top T,after i]
  let g := fun i => if T k i then f i else s i
  have on (i) (hi : T k i) : g i = f i := if_pos hi
  have off (i) (hi : ¬T k i) : g i = s i := if_neg hi
  have hit (i) : T k i ↔ S k (g i) := by
    by_cases hi : T k i
    · rw [on i hi]
      exact iff_of_true hi (good i hi).1
    · rw [off i hi]
      exact (act i).symm
  have inj (i j) (e : g i = g j) : i = j := by
    have same : T k i ↔ T k j := by rw [hit i,hit j,e]
    by_cases hi : T k i
    · have hj := same.mp hi
      rw [on i hi,on j hj] at e
      exact one i j hi hj e
    · rw [off i hi,off j (fun hj => hi (same.mpr hj))] at e
      exact s.inj e
  refine ⟨asPerm g inj,?_,hit,fun i hi => (off i hi).symm⟩
  intro i
  change source S k (g i) = source T k i
  by_cases hi : T k i
  · rw [on i hi]
    exact (good i hi).2
  · rw [off i hi]
    have old := after i
    simpa only [source,if_neg hi,if_neg ((not_congr (act i)).mpr hi)] using old

theorem align_prefix (k : Nat) (incoming : ∀ j, j < k →
    EqualBuckets (T j) (S j) (source T j) (source S j))
    (s : Perm Wire) (aligned : Aligned S T k s) :
    ∃ R, Placement S T R k ∧ R k = s ∧ ∀ j, j ≤ k → Aligned S T j (R j) := by
  induction k generalizing s with
  | zero =>
    exact ⟨fun _ => s,⟨fun _ h => by omega,fun _ h => by omega⟩,
      rfl,fun j hj => by rw [show j = 0 by omega]; exact aligned⟩
  | succ k ih =>
    obtain ⟨r,ar,act,idle⟩ := lift_one aligned (incoming k (by omega))
    obtain ⟨R,p,eq,all⟩ := ih (fun j hj => incoming _ (by omega)) r ar
    let Q := fun a => if a ≤ k then R a else s
    have before (a) (ha : a ≤ k) : Q a = R a := if_pos ha
    have last : Q (k+1) = s := if_neg (by omega)
    refine ⟨Q,⟨?_,?_⟩,last,?_⟩
    · intro j hj i
      rw [before _ (by omega)]
      by_cases hk : j = k
      · rw [hk,eq]
        exact act i
      · exact p.acts _ (by omega) i
    · intro j hj i hi
      rw [before j (by omega)]
      by_cases hk : j = k
      · subst j
        rw [last,eq]
        exact idle _ hi
      · rw [before _ (by omega)]
        exact p.idle _ (by omega) i hi
    · intro j hj
      by_cases hk : j = k+1
      · rw [hk,last]
        exact aligned
      · rw [before _ (by omega)]
        exact all _ (by omega)

theorem Bundles.placement (eq : Bundles S T n) :
    ∃ R, Placement S T R n ∧ ∀ k, k ≤ n → Aligned S T k (R k) := by
  obtain ⟨f,ok,one⟩ := eq.remaining.matching
  let s := asPerm f (fun i j => one i j trivial trivial)
  have hs : Aligned S T n s := fun i => (ok i trivial).2
  obtain ⟨R,p,_,all⟩ := align_prefix _ eq.incoming s hs
  exact ⟨R,p,all⟩

theorem Bundles.equivalent (eq : Bundles S T n) :
    (success empty (segment S 0 n) ↔ success empty (segment T 0 n)) ∧
    h T n full = h S n full ∧ (∀ t, cost S n t ↔ cost T n t) := by
  obtain ⟨R,p,_⟩ := eq.placement
  exact ⟨p.routes,p.score,fun _ => ⟨p.cost,p.inverse.cost⟩⟩

/-- A fixed local order of active wires in each gate, arbitrary and
potentially different from their ambient order. -/
structure Layout (T : Sets) where
  arity : Nat → Nat
  port : ∀ k, Fin (arity k) → Wire
  rank : Nat → Wire → Nat
  index : ∀ k i, rank k (port k i) = i.val
  cover : ∀ k i, T k i ↔ ∃ j, port k j = i

/-- Abstractly, canonicalization may select either transpose representative. -/
structure Canon where
  pick : Mat Wire → Mat Wire
  correct : ∀ B, pick B = B ∨ pick B = mirror B

def optimized (R : Layout T) (C : Canon) (B : Mat Wire) (k : Nat) : Nat → Prop
  | 0 => True
  | d+1 => ∃ g, Allowed (T k) g ∧ legal B g ∧
      increasing (R.port k) (R.rank k) B g ∧ optimized R C (C.pick (update B g)) (k+1) d

theorem optimized_iff (R : Layout T) (C : Canon) (B : Mat Wire) (k d : Nat) :
    optimized R C B k d ↔ success B (segment T k d) := by
  induction d generalizing k B with
  | zero => exact .rfl
  | succ d ih =>
    rw [optimized,segment,success_increasing_iff _ _ (R.index k) (R.cover k)]
    have sel (Y : Mat Wire) : optimized R C (C.pick Y) (k+1) d ↔
        success Y (segment T (k+1) d) := by
      rw [ih]
      rcases C.correct Y with h | h
      · rw [h]
      · rw [h,success_mirror_iff]
    simp only [sel]

/-- The canonical route test for any order obtained by independent
swaps and any wiring with exactly the same bundle counts must succeed.
This transfers full score and exact participation cost as well. -/
theorem retained (hw : Legal W t) (sh : Shuffle (segment (moves W) 0 W.len)
      (segment S 0 W.len)) (eq : Bundles S T W.len) (R : Layout T) (C : Canon) :
    optimized R C empty 0 W.len ∧ h T W.len full = score W ∧ cost T W.len t := by
  obtain ⟨routes,scoreEq,costEq⟩ := eq.equivalent
  refine ⟨(optimized_iff _ _ _ _ _).mpr (routes.mp
    (sh.route (fun _ => id) (route hw))),?_,(costEq _).mp (sh.cost hw.exactCost)⟩
  exact scoreEq.trans (congrFun sh.filter.symm full)

/-- Physical form for a terminal word of a search tree. This variant
requires no choice of local gate orders. -/
theorem physical_of_bundles (hw : Legal W t)
    (sh : Shuffle (segment (moves W) 0 W.len) (segment S 0 W.len))
    (eq : Bundles S T W.len) :
    physical start (segment T 0 W.len) :=
  (from_empty _).mpr (eq.equivalent.1.mp (sh.route (fun _ => id) (route hw)))

/-- An upper cover of reachable matrices at each gate boundary. A
successor may be retained in either orientation. No table equality,
minimality, uniqueness, hash function, or particular sorting is needed.
The closure condition is still required for every fresh-ordered legal gate. -/
structure RouteCover (R : Layout T) (n : Nat) where
  members : Nat → Mat Wire → Prop
  init : members 0 empty
  next : ∀ k, k < n → ∀ B, members k B → ∀ g, Allowed (T k) g → legal B g →
    increasing (R.port k) (R.rank k) B g →
    members (k+1) (update B g) ∨ members (k+1) (mirror (update B g))

theorem RouteCover.advance {R : Layout T} (A : RouteCover R n)
    (k d : Nat) (le : k+d ≤ n) {B : Mat Wire}
    (mem : A.members k B) (ok : success B (segment T k d)) :
    ∃ Y, A.members (k+d) Y := by
  induction d generalizing k B with
  | zero => exact ⟨_,mem⟩
  | succ d ih =>
    rw [segment,success_increasing_iff _ _ (R.index k) (R.cover k)] at ok
    obtain ⟨g,ha,hl,hi,rest⟩ := ok
    rw [show k+d.succ = k+1+d by omega]
    rcases A.next k (by omega) B mem g ha hl hi with fwd | bwd
    · exact ih _ (by omega) fwd rest
    · exact ih _ (by omega) bwd (mirror_success rest)

theorem RouteCover.reject {R : Layout T} (A : RouteCover R n)
    (dead : ∀ B, ¬A.members n B) : ¬physical start (segment T 0 n) := by
  intro hit
  obtain ⟨Y,h⟩ := A.advance 0 n (by omega) A.init ((from_empty _).mp hit)
  rw [Nat.zero_add] at h
  exact dead Y h

/-! ## Exact remaining certificate obligations

Emit t n T means that the search includes the plan of n gates T at cost t.
Only T 0 through T (n-1) matter to the mathematical conclusions.
-/
abbrev Emission := Nat → Nat → Sets → Prop

def Covers (emit : Emission) (t : Nat) :=
  ∀ W B, Legal W t → Layered (segment (moves W) 0 W.len) B → 420 < score W →
    ∃ S T, Shuffle (segment (moves W) 0 W.len) (segment S 0 W.len) ∧
      Bundles S T W.len ∧ emit t W.len T

/-- A checked rejection of the represented plan suffices. The layout
and transpose choice can depend on the plan. An impossible prefix also
excludes every plan extending that prefix. -/
def Rejects (emit : Emission) (t : Nat) :=
  ∀ n T, emit t n T → ∃ R : Layout T, ∃ C : Canon, ¬optimized R C empty 0 n

theorem rejection_from_prefix (R : Layout T) (C : Canon) (k a b : Nat)
    (B : Mat Wire) (le : a ≤ b) (none : ¬optimized R C B k a) :
    ¬optimized R C B k b := by
  intro hit
  apply none
  clear none
  induction a generalizing k b B with
  | zero => trivial
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨g,ha,hl,inc,next⟩ := hit
      exact ⟨g,ha,hl,inc,ih _ b _ (by omega) next⟩

theorem bound_of_routes {emit : Emission} (cov : Covers emit t) (rej : Rejects emit t) :
    WalkBound t 420 := by
  intro W hw
  obtain ⟨V,B,hv,_,_,lay,_,same⟩ := layered_walk hw
  apply Nat.le_of_not_lt
  intro hit
  obtain ⟨S,T,sh,eq,em⟩ := cov V B hv lay (by rwa [same])
  obtain ⟨R,C,none⟩ := rej _ _ em
  exact none (retained hv sh eq R C).1

/-- A conditional theorem only. No Covers or Rejects data from the
numerical search are part of this file. -/
theorem maximum_of_routes (checked : ∀ t, t ≤ 72 →
    ∃ emit, Covers emit t ∧ Rejects emit t) : IsMaximum 420 := by
  have each (t : Nat) (lt : t ≤ 72) : WalkBound t 420 := by
    obtain ⟨_,cov,rej⟩ := checked t lt
    exact bound_of_routes cov rej
  exact exact_if_checked (fun t ht => each t (by omega)) (each _ (by omega)) (each _ (by omega))

#print axioms gate_allowed
#print axioms gate_legal
#print axioms gate_update
#print axioms fresh_iff
#print axioms route
#print axioms Placement.routes
#print axioms Placement.filter
#print axioms Placement.cost
#print axioms commute_update
#print axioms Shuffle.route
#print axioms layer
#print axioms layered_walk
#print axioms Bundles.placement
#print axioms Bundles.equivalent
#print axioms optimized_iff
#print axioms retained
#print axioms physical_of_bundles
#print axioms RouteCover.reject
#print axioms rejection_from_prefix
#print axioms bound_of_routes
#print axioms maximum_of_routes

end
end MarriageChain.Nine.Trace
