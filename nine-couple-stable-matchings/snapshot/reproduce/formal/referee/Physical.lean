import Grouped
/- Auxiliary proof for M(9). OpenAI Codex.
   Realizing disjoint interchanges inside the original Legal walk model. -/
namespace MarriageChain.Grouped
open Nine Classical
noncomputable section

namespace Physical
variable {x y z : Matching 9}
def separate (x y z : Matching 9) := ∀ i, x i ≠ y i → ¬y i ≠ z i
def mid (x y z : Matching 9) : Matching 9 := fun i => if y i = z i then x i else z i

theorem fixed (dis : separate x y z) (i : Fin 9) (a : y i ≠ z i) : x i = y i :=
  Classical.byContradiction (fun b => dis i b a)

theorem before (dis : separate x y z) (i : Fin 9) :
    x i ≠ mid x y z i ↔ y i ≠ z i := by
  unfold mid
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [fixed dis i h]

theorem after (dis : separate x y z) (i : Fin 9) :
    mid x y z i ≠ z i ↔ x i ≠ y i := by
  unfold mid
  split
  · rename_i h
    rw [h]
  · rename_i h
    simp [fixed dis i h]

theorem perm_mid (dis : separate x y z) (px : Perfect x) (py : Perfect y) (pz : Perfect z) :
    Perfect (mid x y z) := by
  have cross (i j : Fin 9) (hi : y i ≠ z i) (hj : y j = z j) (e : z i = x j) :
      False := by
    obtain ⟨k,ek⟩ := py.2 (z i)
    have moving : y k ≠ z k := by
      intro eq
      have ik := pz.1 i k (ek.symm.trans eq)
      subst k
      exact hi eq
    have kj := px.1 k j ((fixed dis k moving).trans (ek.trans e))
    subst k
    exact moving hj
  constructor
  · intro i j eq
    unfold mid at eq
    split at eq <;> split at eq
    · exact px.1 _ _ eq
    · exact False.elim (cross j i (by assumption) (by assumption) eq.symm)
    · exact False.elim (cross i j (by assumption) (by assumption) eq)
    · exact pz.1 _ _ eq
  · intro w
    obtain ⟨i,e⟩ := px.2 w
    by_cases same : y i = z i
    · exact ⟨i,by simp [mid,same,e]⟩
    obtain ⟨j,f⟩ := pz.2 w
    have ne : y j ≠ z j := by
      intro eq
      have ji := py.1 j i (eq.trans (f.trans (e.symm.trans (fixed dis i same))))
      subst j
      exact same eq
    exact ⟨j,by rw [mid,if_neg ne,f]⟩

theorem swap_cycles (dis : separate x y z) (a : SingleCycle x y) (b : SingleCycle y z) :
    SingleCycle x (mid x y z) ∧ SingleCycle (mid x y z) z := by
  constructor
  · obtain ⟨m,l,u,f,inj,steps,diff⟩ := b
    have active (i) : y (f i) ≠ z (f i) := (diff _).mpr ⟨i,rfl⟩
    refine ⟨m,l,u,f,inj,?_,fun i => (before dis i).trans (diff i)⟩
    intro i
    rw [mid,if_neg (active i),steps i,fixed dis _ (active _)]
  · obtain ⟨m,l,u,f,inj,steps,diff⟩ := a
    have same (i) : y (f i) = z (f i) :=
      Classical.byContradiction (dis _ ((diff _).mpr ⟨i,rfl⟩))
    refine ⟨m,l,u,f,inj,?_,fun i => (after dis i).trans (diff i)⟩
    intro i
    rw [mid,if_pos (same _),← same i,steps i]

variable (W : Walk) (k : Nat)

def shifted : Walk where
  len := W.len
  x t := if t = k+1 then mid (W.x k) (W.x (k+1)) (W.x (k+2)) else W.x t

theorem elsewhere (t : Nat) (e : t ≠ k+1) : (shifted W k).x t = W.x t :=
  if_neg e

theorem center : (shifted W k).x (k+1) = mid (W.x k) (W.x (k+1)) (W.x (k+2)) :=
  if_pos rfl

def swapIndex (k t : Nat) := if t = k then k+1 else if t = k+1 then k else t

theorem involution (t : Nat) : swapIndex k (swapIndex k t) = t := by
  by_cases e : t = k
  · subst t
    simp [swapIndex]
  by_cases f : t = k+1
  · subst t
    simp [swapIndex]
  simp [swapIndex,e,f]

theorem bounds (t m : Nat) (b : k+1 < m) : swapIndex k t < m ↔ t < m := by
  unfold swapIndex
  split
  · omega
  split <;> omega

variable {W k} (dis : apart (moves W k) (moves W (k+1)))
include dis

theorem moved (t : Nat) :
    moves (shifted W k) t = moves W (swapIndex k t) := by
  funext i
  apply propext
  unfold moves swapIndex
  split
  · rename_i same
    subst t
    rw [elsewhere W k k (by omega),center]
    exact before dis i
  split
  · rename_i same
    subst t
    rw [center,elsewhere W k (k+2) (by omega)]
    exact after dis i
  rw [elsewhere W k t (by omega),elsewhere W k (t+1) (by omega)]

variable {c : Nat} (ok : Legal W c) (bound : k+1 < W.len)
include ok bound

theorem swap_fresh (t : Nat) (lt : t < W.len) (i : Fin 9) (hit : moves (shifted W k) t i)
    (j : Nat) (le : j ≤ t) :
    (shifted W k).x j i ≠ (shifted W k).x (t+1) i := by
  rw [moved dis t] at hit
  by_cases a : t = k
  · subst t
    rw [swapIndex,if_pos rfl] at hit
    rw [elsewhere W k _ (by omega),center,mid,if_neg hit]
    exact ok.fresh _ bound i hit j (by omega)
  by_cases b : t = k+1
  · subst t
    simp [swapIndex] at hit
    have eq : W.x (k+1) i = W.x (k+2) i := Classical.byContradiction (dis i hit)
    rw [elsewhere W k (k+2) (by omega),← eq]
    by_cases top : j = k+1
    · subst j
      rw [center,mid,if_pos eq]
      exact hit
    rw [elsewhere W k j top]
    exact ok.fresh k (by omega) i hit j (by omega)
  rw [swapIndex,if_neg a,if_neg b] at hit
  rw [elsewhere W k (t+1) (by omega)]
  by_cases e : j = k+1
  · subst j
    rw [center,mid]
    split
    · exact ok.fresh t lt i hit k (by omega)
    · exact ok.fresh t lt i hit (k+2) (by omega)
  rw [elsewhere W k j e]
  exact ok.fresh t lt i hit j le

theorem swap_cost : Enumerates (incidence (shifted W k)) c := by
  let change (p : Fin 9 × Nat) := (p.1,swapIndex k p.2)
  have twice (p) : change (change p) = p := Prod.ext rfl (involution k p.2)
  have equiv (p) : incidence (shifted W k) p ↔ incidence W (change p) := by
    unfold incidence
    rw [moved dis p.2]
    exact and_congr (bounds k p.2 W.len bound).symm Iff.rfl
  obtain ⟨f,hf,one,all⟩ := ok.exactCost
  refine ⟨fun i => change (f i),?_,?_,?_⟩
  · intro i
    apply (equiv _).mpr
    rw [twice]
    exact hf i
  · intro i j eq
    have e := congrArg change eq
    rw [twice,twice] at e
    exact one i j e
  · intro p hp
    obtain ⟨i,e⟩ := all _ ((equiv p).mp hp)
    exact ⟨i,(congrArg change e).trans (twice p)⟩

theorem swap_legal : Legal (shifted W k) c := by
  obtain ⟨first,second⟩ := swap_cycles dis (ok.cycles k (by omega)) (ok.cycles _ bound)
  refine ⟨?_,?_,?_,?_,swap_fresh dis ok bound,swap_cost dis ok bound,ok.short,ok.ceiling⟩
  · rw [elsewhere W k 0 (by omega),ok.start]
  · intro j hj
    change W.len ≤ j at hj
    change (shifted W k).x j = (shifted W k).x W.len
    rw [elsewhere W k j (by omega),elsewhere W k W.len (by omega),ok.constant j hj]
  · intro j
    by_cases e : j = k+1
    · subst j
      rw [center]
      exact perm_mid dis (ok.permutations _) (ok.permutations _) (ok.permutations _)
    rw [elsewhere W k j e]
    exact ok.permutations _
  · intro t ht
    by_cases a : t = k
    · subst t
      rw [elsewhere W k k (by omega),center]
      exact first
    by_cases b : t = k+1
    · subst t
      rw [center,elsewhere W k (k+2) (by omega)]
      exact second
    rw [elsewhere W k _ b,elsewhere W k _ (by omega)]
    exact ok.cycles _ ht


omit dis ok bound

/-- A backwards list L specifies the first length(L) event supports.
    The index labels refer to the original support assignment H. -/
def Runs (W : Walk) (H : Nat → Domain 9) : List Nat → Prop
  | [] => True
  | i :: L => moves W L.length = H i ∧ Runs W H L

variable {H : Nat → Domain 9} {L R : List Nat}

theorem runs_ext {V : Walk} (r : Runs W H L)
    (eq : ∀ t, t < L.length → moves V t = moves W t) : Runs V H L := by
  induction L with
  | nil => exact trivial
  | cons i L ih =>
    rw [Runs] at r ⊢
    rw [List.length_cons] at eq
    exact ⟨(eq _ (by omega)).trans r.1,ih r.2 (fun t b => eq t (by omega))⟩

theorem runs_eval (r : Runs W H L) (D : Domain 9) :
    eval H L D = h (moves W) L.length D := by
  induction L generalizing D with
  | nil => rfl
  | cons i L ih =>
    rw [Runs] at r
    rw [List.length_cons,eval,h,r.1,ih r.2,ih r.2 D]

theorem prefixLen (t : Nat) : (prefixRev t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [prefixRev,List.length_cons,ih]

theorem prefixRuns (W : Walk) (t : Nat) : Runs W (moves W) (prefixRev t) := by
  induction t with
  | zero => exact trivial
  | succ t ih => rw [prefixRev,Runs,prefixLen]; exact ⟨rfl,ih⟩

theorem reorder_length (p : Reorder H L R) : L.length = R.length := by
  induction p with
  | same => rfl
  | swap => rfl
  | under i _ ih => rw [List.length_cons,List.length_cons,ih]
  | trans _ _ a b => exact a.trans b

theorem reorder_walk (p : Reorder H L R) (legal : Legal W c)
    (runs : Runs W H L) (fit : L.length ≤ W.len) :
    ∃ V, Legal V c ∧ V.len = W.len ∧ Runs V H R ∧
      ∀ t, L.length ≤ t → V.x t = W.x t := by
  induction p generalizing W with
  | same => exact ⟨W,legal,rfl,runs,fun _ _ => rfl⟩
  | @under L R i p ih =>
    rw [Runs] at runs
    rw [List.length_cons] at fit
    obtain ⟨V,hv,len,tail,afterEq⟩ := ih legal runs.2 (by omega)
    refine ⟨V,hv,len,?_,?_⟩
    · rw [Runs]
      refine ⟨?_,tail⟩
      rw [← reorder_length p]
      unfold moves
      funext m
      rw [afterEq _ (by omega),afterEq _ (by omega)]
      exact congrFun runs.1 m
    · intro t ht
      rw [List.length_cons] at ht
      exact afterEq t (by omega)
  | @swap i j L apartij =>
    rw [Runs,Runs,List.length_cons] at runs
    rw [List.length_cons,List.length_cons] at fit
    have sep : apart (moves W L.length) (moves W (L.length+1)) := by
      rw [runs.1,runs.2.1]
      exact fun m j' i' => apartij m i' j'
    refine ⟨shifted W L.length,swap_legal sep legal (by omega),rfl,?_,?_⟩
    · rw [Runs,Runs,List.length_cons,moved sep,moved sep]
      refine ⟨?_,?_,runs_ext runs.2.2 ?_⟩
      · simp [swapIndex,runs.2.1]
      · simp [swapIndex,runs.1]
      · intro t lt
        rw [moved sep,swapIndex,if_neg (by omega),if_neg (by omega)]
    · intro t ht
      rw [List.length_cons,List.length_cons] at ht
      exact elsewhere W _ t (by omega)
  | @trans L M R p q a b =>
    obtain ⟨V,hv,len,middle,afterV⟩ := a legal runs fit
    have eq := reorder_length p
    obtain ⟨U,hu,len',last,afterU⟩ := b hv middle (by omega)
    exact ⟨U,hu,len'.trans len,last,fun t e => (afterU t (by omega)).trans (afterV t e)⟩

theorem reorder_prefix {t : Nat} (p : Reorder (moves W) (prefixRev t) R)
    (legal : Legal W c) (fit : t ≤ W.len) :
    ∃ V, Legal V c ∧ V.len = W.len ∧ R.length = t ∧ Runs V (moves W) R ∧
      (∀ u, t ≤ u → V.x u = W.x u) ∧ ∀ D, h (moves V) t D = h (moves W) t D := by
  obtain ⟨V,hv,len,run,afterV⟩ := reorder_walk p legal (prefixRuns W t) (by rw [prefixLen]; exact fit)
  have eq := reorder_length p
  rw [prefixLen] at eq
  rw [prefixLen] at afterV
  refine ⟨V,hv,len,eq.symm,run,afterV,?_⟩
  intro D
  have orig := runs_eval (prefixRuns W t) D
  have last := runs_eval run D
  rw [prefixLen,reorder_eval _ p] at orig
  rw [← eq] at last
  exact last.symm.trans orig


def window (V : Walk) (b j : Nat) : Domain 9 := moves V (b+j)

theorem runs_tail {V : Walk} (p : Runs V H (L ++ R)) :
    (∀ D, eval H L D = h (window V R.length) L.length D) ∧
    (∀ j, j < L.length → ∃ i ∈ L, window V R.length j = H i) := by
  induction L with
  | nil => exact ⟨fun _ => rfl,fun _ h => by simp at h⟩
  | cons i L ih =>
    rw [List.cons_append,Runs,List.length_append,Nat.add_comm] at p
    have q : window V R.length L.length = H i := p.1
    obtain ⟨ev,hit⟩ := ih p.2
    constructor
    · intro D
      rw [eval,List.length_cons,h,q,ev,ev D]
    · intro j lt
      rw [List.length_cons] at lt
      by_cases eq : j = L.length
      · exact ⟨i,by simp,eq.symm ▸ q⟩
      obtain ⟨m,a,b⟩ := hit _ (by omega : j < L.length)
      exact ⟨m,List.mem_cons_of_mem _ a,b⟩

def evalCost (H : Nat → Domain 9) (w : Domain 9 → Nat) :
    List Nat → Domain 9 → Nat
  | [], _ => 0
  | i :: L, D => if includes D (H i) then evalCost H w L D + w (H i)
                  else evalCost H w L (avoid D (H i))

theorem runs_cost {V : Walk} (p : Runs V H (L ++ R)) (w : Domain 9 → Nat)
    (D : Domain 9) :
    evalCost H w L D = cost (window V R.length) (w ∘ window V R.length) L.length D := by
  induction L generalizing D with
  | nil => rfl
  | cons i L ih =>
    rw [List.cons_append,Runs,List.length_append,Nat.add_comm] at p
    have q : window V R.length L.length = H i := p.1
    rw [evalCost,List.length_cons,cost,Function.comp_apply,q,ih p.2 D,ih p.2]

theorem trim_cost (H : Nat → Domain 9) (w : Domain 9 → Nat) (t : Nat) (D E : Domain 9) :
    evalCost H w (trim H t D) E = cost H (w ∘ H) t (meet D E) := by
  induction t generalizing D E with
  | zero => rfl
  | succ t ih =>
    have test : includes (meet D E) (H t) ↔ includes D (H t) ∧ includes E (H t) :=
      ⟨fun e => ⟨fun i hi => (e i hi).1,fun i hi => (e i hi).2⟩,
       fun e i hi => ⟨e.1 i hi,e.2 i hi⟩⟩
    rw [trim,cost,test]
    by_cases inc : includes D (H t)
    · have om : meet D (avoid E (H t)) = avoid (meet D E) (H t) := by
        funext i
        exact propext ⟨fun a => ⟨⟨a.1,a.2.1⟩,a.2.2⟩,fun a => ⟨a.1.1,a.1.2,a.2⟩⟩
      rw [if_pos inc,evalCost,ih D E,ih D _,om]
      simp [inc]
    · have om : meet (avoid D (H t)) E = avoid (meet D E) (H t) := by
        funext i
        exact propext ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩
      rw [if_neg inc,ih,om]
      simp [inc]

/-- The same reordered walk realizes every query and every choice of
    support weight on the whole restricted submarket simultaneously. -/
theorem physical_filter {t : Nat} (legal : Legal W c) (fit : t ≤ W.len) (D : Domain 9) :
    ∃ V b l, Legal V c ∧ V.len = W.len ∧ b+l = t ∧
      (∀ u, t ≤ u → V.x u = W.x u) ∧
      (∀ E, h (moves V) t E = h (moves W) t E) ∧
      (∀ j, j < l → includes D (window V b j)) ∧
      (∀ E, h (window V b) l E = h (moves W) t (meet D E)) ∧
      (∀ w E, cost (window V b) (w ∘ window V b) l E =
        cost (moves W) (w ∘ moves W) t (meet D E)) := by
  obtain ⟨rest,p⟩ := trim_last (moves W) t D
  obtain ⟨V,hv,len,q,run,same,ev⟩ := reorder_prefix p legal fit
  obtain ⟨scoreEq,occ⟩ := runs_tail run
  rw [List.length_append,Nat.add_comm] at q
  refine ⟨V,rest.length,(trim (moves W) t D).length,hv,len,q,same,ev,?_,?_,?_⟩
  · intro j lt
    obtain ⟨i,sel,e⟩ := occ j lt
    obtain ⟨bound,ok⟩ := trimmed_ok (moves W) t D
    rw [e]
    exact fun m hm => (ok i (bound i sel) sel m hm).1
  · intro E
    rw [← scoreEq,trim_eval]
  · intro w E
    rw [← runs_cost run w E,trim_cost]

/-- Smaller market with one label for each man and his wife at the start
    of the segment. Idle labels may also be included. -/
structure Local {m : Nat} (U : Nat → Matching m) (l : Nat) : Prop where
  start : U 0 = id
  perfect : ∀ t, t ≤ l → Perfect (U t)
  cycles : ∀ t, t < l → SingleCycle (U t) (U (t+1))
  fresh : ∀ t, t < l → ∀ a, U t a ≠ U (t+1) a → ∀ j, j ≤ t → U j a ≠ U (t+1) a

variable {m b l : Nat} {V : Walk} (p : Fin m → Fin 9)
def Support (V : Walk) (b l : Nat) (p : Fin m → Fin 9) :=
  ∀ t, t < l → ∀ i, window V b t i → ∃ a, p a = i

def Identifies (V : Walk) (b l : Nat) (p : Fin m → Fin 9) (U : Nat → Matching m) :=
  ∀ t, t ≤ l → ∀ a, V.x b (p (U t a)) = V.x (b+t) (p a)

theorem on_market (legal : Legal V c) (_fit : b+l ≤ V.len)
    (support : Support V b l p) (t : Nat) (ht : t ≤ l) (a : Fin m) :
    ∃ j, V.x b (p j) = V.x (b+t) (p a) := by
  obtain ⟨i,e⟩ := (legal.permutations b).2 (V.x (b+t) (p a))
  by_cases inside : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := inside
    exact ⟨j,e⟩
  have idle : ∀ j, j ≤ l → V.x b i = V.x (b+j) i := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro le
      have eq : ¬window V b j i := fun sel => inside (support j le i sel)
      exact (ih (by omega)).trans (Classical.byContradiction eq)
  have ip := (legal.permutations (b+t)).1 i (p a) ((idle t ht).symm.trans e)
  exact False.elim (inside ⟨a,ip.symm⟩)

theorem localize (legal : Legal V c) (fit : b+l ≤ V.len)
    (pinj : Function.Injective p) (support : Support V b l p) :
    ∃ U : Nat → Matching m, Local U l ∧ Identifies V b l p U := by
  let U (t : Nat) (a : Fin m) := if ht : t ≤ l then
    choose (on_market p legal fit support t ht a) else a
  have eq : Identifies V b l p U := by
    intro t ht a
    rw [show U t a = _ from dif_pos ht]
    exact choose_spec (on_market p legal fit support t ht a)
  have qinj : Function.Injective (V.x b ∘ p) :=
    fun _ _ e => pinj ((legal.permutations b).1 _ _ e)
  have active (t : Nat) (ht : t < l) (a : Fin m) :
      U t a ≠ U (t+1) a ↔ window V b t (p a) := by
    unfold window moves
    rw [← eq t (by omega),Nat.add_assoc b t 1,← eq (t+1) ht]
    exact ⟨fun ne e => ne (qinj e),fun ne e => ne (congrArg (V.x b ∘ p) e)⟩
  refine ⟨U,⟨?_,?_,?_,?_⟩,eq⟩
  · funext a
    exact qinj (eq 0 (by omega) a)
  · intro t ht
    have inj : Function.Injective (U t) := by
      intro a d e
      have u := congrArg (V.x b ∘ p) e
      simp only [Function.comp_apply,eq t ht] at u
      exact pinj ((legal.permutations _).1 _ _ u)
    refine ⟨fun i j => @inj i j,?_⟩
    intro j
    by_cases yes : ∃ i, U t i = j
    · exact yes
    let f : Fin (m+1) → Fin m := fun i => if h : i.val < m then U t ⟨i.val,h⟩ else j
    have one (i k) (e : f i = f k) : i = k := by
      unfold f at e
      split at e <;> split at e
      · exact Fin.ext (congrArg (@Fin.val m) (inj e))
      · exact False.elim (yes ⟨_,e⟩)
      · exact False.elim (yes ⟨_,e.symm⟩)
      · exact Fin.ext (by omega)
    have := fin_size_bound f one
    omega
  · intro t ht
    obtain ⟨r,low,_,f,one,step,diff⟩ := legal.cycles (b+t) (by omega)
    have existsF (a : Fin r) := support t ht _ ((diff (f a)).mpr ⟨a,rfl⟩)
    let g := fun a => choose (existsF a)
    have gspec (a) : p (g a) = f a := choose_spec (existsF a)
    have ginj (i j) (e : g i = g j) : i = j :=
      one _ _ ((gspec i).symm.trans ((congrArg p e).trans (gspec j)))
    refine ⟨r,low,fin_size_bound g ginj,g,ginj,?_,?_⟩
    · intro a
      apply qinj
      simp only [Function.comp_apply,eq (t+1) ht,eq t (by omega),gspec]
      exact step a
    · intro a
      rw [active t ht]
      unfold window moves
      rw [diff]
      constructor
      · rintro ⟨i,e⟩
        exact ⟨i,pinj ((gspec i).trans e)⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i,(gspec i).symm⟩
  · intro t ht i changed j le e
    have old := legal.fresh (b+t) (by omega) (p i) ((active t ht i).mp changed) (b+j) (by omega)
    exact old ((eq j (by omega) i).symm.trans
      ((congrArg (V.x b ∘ p) e).trans (eq _ ht i)))


def lmoves {m : Nat} (U : Nat → Matching m) (t : Nat) : Domain m :=
  fun a => U t a ≠ U (t+1) a

def restrict (D : Domain 9) : Domain m := fun a => D (p a)

theorem restriction_counts {U : Nat → Matching m} (legal : Legal V c)
    (pinj : Function.Injective p) (support : Support V b l p)
    (eq : Identifies V b l p U) (E : Domain 9) (w : Domain m → Nat) :
    h (lmoves U) l (restrict p E) = h (window V b) l E ∧
    cost (lmoves U) (w ∘ lmoves U) l (restrict p E) =
      cost (window V b) ((w ∘ restrict p) ∘ window V b) l E := by
  have qinj : Function.Injective (V.x b ∘ p) :=
    fun _ _ e => pinj ((legal.permutations b).1 _ _ e)
  have active (t : Nat) (ht : t < l) : lmoves U t = restrict p (window V b t) := by
    funext a
    apply propext
    unfold lmoves restrict window moves
    rw [← eq t (by omega),Nat.add_assoc b t 1,← eq (t+1) ht]
    exact ⟨fun ne e => ne (qinj e),fun ne e => ne (congrArg (V.x b ∘ p) e)⟩
  suffices ∀ k, k ≤ l → ∀ D, h (lmoves U) k (restrict p D) = h (window V b) k D ∧
      cost (lmoves U) (w ∘ lmoves U) k (restrict p D) =
        cost (window V b) ((w ∘ restrict p) ∘ window V b) k D from
    this l (by omega) E
  intro k
  induction k with
  | zero => exact fun _ _ => ⟨rfl,rfl⟩
  | succ k ih =>
    intro le D
    have test : includes (restrict p D) (lmoves U k) ↔ includes D (window V b k) := by
      rw [active k le]
      constructor
      · intro inc i hit
        obtain ⟨a,rfl⟩ := support k le i hit
        exact inc a hit
      · exact fun inc a hit => inc _ hit
    have omitted : avoid (restrict p D) (lmoves U k) = restrict p (avoid D (window V b k)) := by
      rw [active k le]
      rfl
    obtain ⟨i1,i2⟩ := ih (by omega) D
    obtain ⟨o1,o2⟩ := ih (by omega) (avoid D (window V b k))
    rw [h,h,cost,cost,test,omitted,i1,i2,o1,o2]
    simp only [Function.comp_apply,active k le,true_and]

/-- The count and every subset-cost query transfer to one and the same
    genuine smaller-order history, with idle padding allowed. -/
theorem physical_restriction {t : Nat} {D : Domain 9}
    (legal : Legal W c) (fit : t ≤ W.len) (pinj : Function.Injective p)
    (covers : ∀ i, D i → ∃ a, p a = i) :
    ∃ (U : Nat → Matching m) (l : Nat), Local U l ∧
      h (lmoves U) l full = h (moves W) t D ∧
      (∀ E, h (lmoves U) l (restrict p E) = h (moves W) t (meet D E)) ∧
      (∀ w E, cost (lmoves U) (w ∘ lmoves U) l (restrict p E) =
        cost (moves W) ((w ∘ restrict p) ∘ moves W) t (meet D E)) := by
  obtain ⟨V,b,l,hv,len,bl,_,_,inside,scoreEq,costEq⟩ := physical_filter legal fit D
  have lives : Support V b l p := fun j lt i hi => covers i (inside j lt i hi)
  obtain ⟨U,localOK,ident⟩ := localize p hv (by omega : b+l ≤ V.len) pinj lives
  have scoreAll (E) := (restriction_counts p hv pinj lives ident E (fun _ => 0)).1.trans (scoreEq E)
  refine ⟨U,l,localOK,?_,scoreAll,?_⟩
  · have eq : meet D full = D := by
      funext i
      exact propext ⟨fun a => a.1,fun a => ⟨a,trivial⟩⟩
    have all := scoreAll full
    rw [eq] at all
    exact all
  · intro w E
    exact (restriction_counts p hv pinj lives ident E w).2.trans (costEq _ E)

#print axioms perm_mid
#print axioms swap_cycles
#print axioms moved
#print axioms swap_fresh
#print axioms swap_cost
#print axioms swap_legal
#print axioms reorder_walk
#print axioms reorder_prefix
#print axioms physical_filter
#print axioms localize
#print axioms restriction_counts
#print axioms physical_restriction
end Physical
end
end MarriageChain.Grouped
