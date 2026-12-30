import Physical
/- Auxiliary proof for M(9), OpenAI Codex.
   Finite histories in latest-first notation, as in Grouped.lean. -/
namespace MarriageChain.Grouped.Height
open Classical Nine Physical
variable {n : Nat} (H : Nat → Domain n)

def Disjoint (i j : Nat) := apart (H i) (H j)
def Meets (i j : Nat) := ∃ a, H i a ∧ H j a
def Hits (i : Nat) (A : List Nat) := ∃ j ∈ A, Meets H i j
def Previous (A : List Nat) : List (List Nat) → Prop
  | [] => True
  | B :: _ => ∀ i ∈ A, Hits H i B

/-- Blocks appear latest first. Thus the next block in the list is the
    preceding layer in time. Every pair in a block has disjoint support. -/
def Layers : List (List Nat) → Prop
  | [] => True
  | A :: T => A ≠ [] ∧ A.Pairwise (Disjoint H) ∧ Previous H A T ∧ Layers T

theorem misses {i : Nat} {A : List Nat} (no : ¬Hits H i A) :
    ∀ j ∈ A, Disjoint H i j :=
  fun j mem m a b => no ⟨j,mem,m,a,b⟩

theorem under_many (A : List Nat) {L R : List Nat} (p : Reorder H L R) :
    Reorder H (A ++ L) (A ++ R) := by
  induction A with
  | nil => exact p
  | cons i A ih => exact .under i ih

/-- When the new event misses the top layer, it is placed in that layer
    or moved through it. In either case the old top layer is retained
    as a subset of the new top layer. -/
theorem insert_miss (i : Nat) (A : List Nat) (T : List (List Nat))
    (ok : Layers H (A :: T)) (no : ¬Hits H i A) :
    ∃ B U, Layers H (B :: U) ∧ (∀ j ∈ A, j ∈ B) ∧
      Reorder H (i :: (A :: T).flatten) (B :: U).flatten := by
  induction T generalizing A with
  | nil =>
    rw [Layers] at ok
    obtain ⟨_,pair,_,_⟩ := ok
    refine ⟨i :: A,[],?_,fun j m => List.mem_cons_of_mem _ m,.same _⟩
    rw [Layers]
    exact ⟨by simp,List.pairwise_cons.mpr ⟨misses H no,pair⟩,trivial,trivial⟩
  | cons B T ih =>
    rw [Layers,Previous] at ok
    obtain ⟨ne,pair,linked,tail⟩ := ok
    by_cases hit : Hits H i B
    · refine ⟨i :: A,B :: T,?_,fun j m => List.mem_cons_of_mem _ m,.same _⟩
      rw [Layers,Previous]
      refine ⟨by simp,List.pairwise_cons.mpr ⟨misses H no,pair⟩,?_,tail⟩
      intro j m
      cases List.mem_cons.mp m with
      | inl e => exact e.symm ▸ hit
      | inr e => exact linked j e
    · obtain ⟨C,U,layout,sub,p⟩ := ih B tail hit
      refine ⟨A,C :: U,?_,fun _ m => m,?_⟩
      · rw [Layers,Previous]
        refine ⟨ne,pair,?_,layout⟩
        intro j m
        obtain ⟨k,a,e⟩ := linked j m
        exact ⟨k,sub _ a,e⟩
      · exact .trans (bubble H i A (B :: T).flatten (misses H no))
          (under_many H A p)

theorem schedule (L : List Nat) :
    ∃ T, Layers H T ∧ Reorder H L T.flatten := by
  induction L with
  | nil => exact ⟨[],trivial,.same []⟩
  | cons i L ih =>
    obtain ⟨T,ok,p⟩ := ih
    cases T with
    | nil =>
      refine ⟨[[i]],?_,.under i p⟩
      rw [Layers]
      exact ⟨by simp,by simp,trivial,trivial⟩
    | cons A T =>
      by_cases hit : Hits H i A
      · refine ⟨[i] :: A :: T,?_,.under i p⟩
        rw [Layers,Previous]
        exact ⟨by simp,by simp,by simpa using hit,ok⟩
      · obtain ⟨B,U,layout,_,q⟩ := insert_miss H i A T ok hit
        exact ⟨B :: U,layout,.trans (.under i p) q⟩

/-- No event occurrence is deleted, duplicated, or invented. -/
theorem perm {L R : List Nat} (p : Reorder H L R) : L.Perm R := by
  induction p with
  | same => exact .refl _
  | swap => exact .swap _ _ _
  | under i _ ih => exact .cons i ih
  | trans _ _ a b => exact .trans a b

variable {W : Walk} {c : Nat}

theorem legal_schedule (ok : Legal W c) :
    ∃ (T : List (List Nat)) (V : Walk),
      Layers (moves W) T ∧ Reorder (moves W) (prefixRev W.len) T.flatten ∧
      (prefixRev W.len).Perm T.flatten ∧
      Legal V c ∧ V.len = W.len ∧ T.flatten.length = W.len ∧
      Runs V (moves W) T.flatten ∧
      (∀ u, W.len ≤ u → V.x u = W.x u) ∧
      (∀ D, h (moves V) V.len D = h (moves W) W.len D) ∧ score V = score W := by
  obtain ⟨T,layout,p⟩ := schedule (moves W) (prefixRev W.len)
  obtain ⟨V,hv,len,l,run,future,count⟩ := reorder_prefix p ok (Nat.le_refl _)
  refine ⟨T,V,layout,p,perm _ p,hv,len,l,run,future,?_,?_⟩
  · rw [len]
    exact count
  · rw [score,score,len,count]


/-- A chain of d older events, each sharing a participant with the
    immediately younger event of the chain. i starts the chain. -/
inductive Path : Nat → List Nat → Nat → Prop where
  | zero (i L) : Path i L 0
  | skip {i L d} (j : Nat) : Path i L d → Path i (j :: L) d
  | take {i j L d} : Meets H i j → Path j L d → Path i (j :: L) (d+1)

theorem path_prefix {i d : Nat} {L : List Nat} (A : List Nat) (p : Path H i L d) :
    Path H i (A ++ L) d := by
  induction A with
  | nil => exact p
  | cons j _ ih => exact .skip j ih

theorem path_step {i j d : Nat} {L A : List Nat}
    (inA : j ∈ A) (hit : Meets H i j) (tail : Path H j L d) : Path H i (A ++ L) (d+1) := by
  induction inA with
  | head T => exact .take hit (path_prefix H T tail)
  | tail k _ ih => exact .skip k ih

theorem path_drop {i d : Nat} {A L : List Nat}
    (miss : ∀ j ∈ A, Disjoint H i j) (p : Path H i (A ++ L) d) : Path H i L d := by
  induction A with
  | nil => exact p
  | cons j A ih =>
    rw [List.cons_append] at p
    cases p with
    | zero => exact .zero _ _
    | skip _ t => exact ih (fun k h => miss k (List.mem_cons_of_mem _ h)) t
    | take h _ =>
      obtain ⟨a,ai,aj⟩ := h
      exact False.elim (miss j (by simp) a ai aj)

theorem path_bound_block {A L : List Nat} {c : Nat}
    (pair : A.Pairwise (Disjoint H)) (cap : ∀ i d, Path H i L d → d ≤ c) :
    ∀ i d, Path H i (A ++ L) d → d ≤ c+1 := by
  induction A with
  | nil =>
    intro i d p
    exact Nat.le_succ_of_le (cap i d p)
  | cons j A ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp pair
    intro i d p
    rw [List.cons_append] at p
    cases p with
    | zero => exact Nat.zero_le _
    | skip _ tail => exact ih rest _ _ tail
    | take hit tail => exact Nat.succ_le_succ (cap _ _ (path_drop H head tail))

theorem path_bound {T : List (List Nat)} (ok : Layers H T) :
    ∀ i d, Path H i T.flatten d → d ≤ T.length := by
  induction T with
  | nil =>
    intro i d p
    change Path H i [] d at p
    cases p with
    | zero => exact Nat.zero_le _
  | cons A T ih =>
    rw [Layers] at ok
    exact path_bound_block H ok.2.1 (ih ok.2.2.2)

theorem path_attained {A : List Nat} {T : List (List Nat)} (ok : Layers H (A :: T))
    (i : Nat) (member : i ∈ A) : Path H i T.flatten T.length := by
  induction T generalizing A i with
  | nil => exact .zero _ _
  | cons B T ih =>
    rw [Layers,Previous] at ok
    obtain ⟨j,mem,hit⟩ := ok.2.2.1 i member
    exact path_step H mem hit (ih ok.2.2.2 j mem)

/-- In a displayed block A with older blocks T, every occurrence i has
    longest predecessor chain length exactly |T|. Here S is the part of
    its own layer executed before i and hence also appears in its past. -/
theorem exact_height {P S : List Nat} {T : List (List Nat)} {i : Nat}
    (ok : Layers H ((P ++ i :: S) :: T)) :
    Path H i (S ++ T.flatten) T.length ∧
    ∀ d, Path H i (S ++ T.flatten) d → d ≤ T.length := by
  have witness := path_attained H ok i (by simp)
  rw [Layers] at ok
  have head := (List.pairwise_cons.mp (List.pairwise_append.mp ok.2.1).2.1).1
  exact ⟨path_prefix H S witness,fun d p => path_bound H ok.2.2.2 _ d (path_drop H head p)⟩


/-- Every supported interleaving has at most four simultaneous cycles.
    Choose two distinct labels per cycle and use the original pigeonhole lemma. -/
theorem width {G : Nat → Domain 9} {A : List Nat}
    (pair : A.Pairwise (Disjoint G)) (arity : ∀ i ∈ A, two (G i)) : A.length ≤ 4 := by
  let f := fun i : Fin A.length => A[i.val]
  have pick (i : Fin A.length) := arity (f i) (List.getElem_mem i.isLt)
  let x (i) := choose (pick i)
  let y (i) := choose (choose_spec (pick i))
  have good (i) : x i ≠ y i ∧ G (f i) (x i) ∧ G (f i) (y i) :=
    choose_spec (choose_spec (pick i))
  let slot (k : Fin (2*A.length)) : Fin A.length := ⟨k.val / 2,by omega⟩
  let label (k : Fin (2*A.length)) := if k.val % 2 = 0 then x (slot k) else y (slot k)
  have used (k) : G (f (slot k)) (label k) := by
    unfold label
    split
    · exact (good _).2.1
    · exact (good _).2.2
  have ordered (i j : Fin (2*A.length)) (eq : label i = label j) :
      ¬(slot i).val < (slot j).val := by
    intro lt
    have a := List.pairwise_iff_getElem.mp pair _ _ (slot i).isLt (slot j).isLt lt
    have b := used i
    rw [eq] at b
    exact a _ b (used j)
  have inj (i j : Fin (2*A.length)) (eq : label i = label j) : i = j := by
    have a := ordered i j eq
    have b := ordered j i eq.symm
    have e : slot i = slot j := Fin.ext (by omega)
    have ev : i.val/2 = j.val/2 := congrArg Fin.val e
    unfold label at eq
    rw [e] at eq
    split at eq <;> split at eq
    · exact Fin.ext (by omega)
    · exact False.elim ((good _).1 eq)
    · exact False.elim ((good _).1 eq.symm)
    · exact Fin.ext (by omega)
  have := fin_size_bound label inj
  omega

theorem drop_layers (P T : List (List Nat)) (ok : Layers H (P ++ T)) : Layers H T := by
  induction P with
  | nil => exact ok
  | cons A _ ih =>
    rw [List.cons_append,Layers] at ok
    exact ih ok.2.2.2

theorem runs_suffix {V : Walk} {G : Nat → Domain 9}
    (P T : List Nat) (r : Runs V G (P ++ T)) : Runs V G T := by
  induction P with
  | nil => exact r
  | cons i _ ih =>
    rw [List.cons_append,Runs] at r
    exact ih r.2

theorem runs_back {V : Walk} {G : Nat → Domain 9}
    (L R : List Nat) (r : Runs V G (L ++ R)) :
    L.map G = back (moves V) R.length L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.cons_append,Runs,List.length_append,Nat.add_comm] at r
    rw [List.map_cons,List.length_cons,back,ih r.2,r.1]

/-- Concrete layer shape, using the exact segment of the resulting legal
    walk and the same 'back' operator as Grouped.grouped_layer. -/
theorem layer_shape {V : Walk} {G : Nat → Domain 9}
    {P T : List (List Nat)} {A : List Nat} (ok : Legal V c)
    (layout : Layers G (P ++ A :: T))
    (run : Runs V G (P ++ A :: T).flatten)
    (len : (P ++ A :: T).flatten.length = V.len) :
    1 ≤ A.length ∧ A.length ≤ 4 ∧
    A.map G = back (moves V) T.flatten.length A.length ∧
    (back (moves V) T.flatten.length A.length).Pairwise apart ∧
    Previous G A T := by
  have tail := drop_layers G P _ layout
  rw [Layers] at tail
  rw [List.flatten_append,List.flatten_cons] at run len
  rw [List.length_append,List.length_append] at len
  have eq := runs_back A T.flatten (runs_suffix P.flatten _ run)
  have a (i) (m : i ∈ A) : two (G i) := by
    have hit : G i ∈ back (moves V) T.flatten.length A.length := by
      rw [← eq]
      exact List.mem_map.mpr ⟨i,m,rfl⟩
    obtain ⟨j,b,e⟩ := back_mem _ _ _ _ hit
    rw [e]
    obtain ⟨r,low,_,f,one,_,diff⟩ := ok.cycles j (by omega)
    let u : Fin r := ⟨0,by omega⟩
    let v : Fin r := ⟨1,by omega⟩
    exact ⟨f u,f v,fun q => Nat.zero_ne_one (congrArg Fin.val (one _ _ q)),
      (diff _).mpr ⟨u,rfl⟩,(diff _).mpr ⟨v,rfl⟩⟩
  refine ⟨List.length_pos_iff.mpr tail.1,width tail.2.1 a,eq,?_,tail.2.2.1⟩
  rw [← eq,List.pairwise_map]
  exact tail.2.1


theorem disj_rev {i j : Nat} (dis : Disjoint H i j) : Disjoint H j i :=
  fun m a b => dis m b a

theorem Path.swap {i j a d : Nat} {L : List Nat} (dis : Disjoint H i j)
    (p : Path H a (i :: j :: L) d) : Path H a (j :: i :: L) d := by
  cases p with
  | zero => exact .zero _ _
  | skip _ tail =>
    cases tail with
    | zero => exact .zero _ _
    | skip _ old => exact .skip _ (.skip _ old)
    | take meet old => exact .take meet (.skip _ old)
  | take hit tail =>
    have no : ∀ b ∈ [j], Disjoint H i b := by simpa using dis
    exact .skip _ (.take hit (path_drop H no tail))

theorem path_iff {L R : List Nat} (p : Reorder H L R) (i d : Nat) :
    Path H i L d ↔ Path H i R d := by
  induction p generalizing i d with
  | same => exact Iff.rfl
  | swap dis => exact ⟨Path.swap H dis,Path.swap H (disj_rev H dis)⟩
  | trans _ _ a b => exact (a _ _).trans (b _ _)
  | under j _ ih =>
    constructor
    · intro q
      cases q with
      | zero => exact .zero _ _
      | skip _ tail => exact .skip _ ((ih _ _).mp tail)
      | take hit tail => exact .take hit ((ih _ _).mp tail)
    · intro q
      cases q with
      | zero => exact .zero _ _
      | skip _ tail => exact .skip _ ((ih _ _).mpr tail)
      | take hit tail => exact .take hit ((ih _ _).mpr tail)

/-- Event i occurs with a predecessor chain of length d. -/
def Reached (i d : Nat) : List Nat → Prop
  | [] => False
  | j :: L => (i = j ∧ Path H i L d) ∨ Reached i d L

theorem reached_swap {i j a d : Nat} {L : List Nat} (dis : Disjoint H i j)
    (p : Reached H a d (i :: j :: L)) : Reached H a d (j :: i :: L) := by
  rw [Reached,Reached] at p ⊢
  rcases p with ⟨rfl,tail⟩ | ⟨rfl,tail⟩ | r
  · exact Or.inr (Or.inl ⟨rfl,path_drop H (A:=[j]) (by simpa using dis) tail⟩)
  · exact Or.inl ⟨rfl,.skip _ tail⟩
  · exact Or.inr (Or.inr r)

theorem reached_iff {L R : List Nat} (p : Reorder H L R) (i d : Nat) :
    Reached H i d L ↔ Reached H i d R := by
  induction p with
  | same => exact Iff.rfl
  | swap dis => exact ⟨reached_swap H dis,reached_swap H (disj_rev H dis)⟩
  | trans _ _ a b => exact a.trans b
  | under j q ih => rw [Reached,Reached,ih,path_iff H q]

theorem reached_mem {i d : Nat} {L : List Nat} (r : Reached H i d L) : i ∈ L := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [Reached] at r
    exact List.mem_cons.mpr (r.imp And.left ih)

theorem at_unique (P Q : List Nat) (i d : Nat) (nd : (P ++ i :: Q).Nodup) :
    Reached H i d (P ++ i :: Q) ↔ Path H i Q d := by
  induction P with
  | nil =>
    rw [List.nil_append] at nd ⊢
    rw [Reached]
    have no : ¬Reached H i d Q := fun r => (List.nodup_cons.mp nd).1 (reached_mem H r)
    simp [no]
  | cons j P ih =>
    rw [List.cons_append] at nd ⊢
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp nd
    have ne : i ≠ j := by
      intro eq
      subst j
      exact miss (by simp)
    rw [Reached,ih ok]
    simp [ne]

theorem pref_mem (t i : Nat) : i ∈ prefixRev t ↔ i < t := by
  induction t with
  | zero => simp [prefixRev]
  | succ t ih => rw [prefixRev,List.mem_cons,ih]; omega

theorem pref_unique (t : Nat) : (prefixRev t).Nodup := by
  induction t with
  | zero => exact .nil
  | succ t ih =>
    rw [prefixRev,List.nodup_cons,pref_mem]
    exact ⟨Nat.lt_irrefl _,ih⟩

theorem original_iff {i t : Nat} (lt : i < t) (d : Nat) :
    Reached H i d (prefixRev t) ↔ Path H i (prefixRev i) d := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [prefixRev]
    by_cases eq : i = t
    · subst t
      exact at_unique H [] (prefixRev i) i d (pref_unique (i+1))
    · rw [Reached,ih (by omega)]
      simp [eq]

/-- Original walk. The first layer has zero older predecessors, so
    adding one to this longest length gives the one-based height. -/
theorem original_height {P T : List (List Nat)} {A B : List Nat} {i t : Nat}
    (layered : Layers H (P ++ (A ++ i :: B) :: T))
    (r : Reorder H (prefixRev t) (P ++ (A ++ i :: B) :: T).flatten) :
    i < t ∧ Path H i (prefixRev i) T.length ∧
      ∀ d, Path H i (prefixRev i) d → d ≤ T.length := by
  obtain ⟨attained,cap⟩ := exact_height H (drop_layers H P _ layered)
  rw [List.flatten_append,List.flatten_cons,List.append_assoc,List.cons_append,
      ← List.append_assoc P.flatten] at r
  have a := perm H r
  have lt : i < t := (pref_mem _ _).mp (a.mem_iff.mpr (by simp))
  have eq (d) : Path H i (prefixRev i) d ↔ Path H i (B ++ T.flatten) d :=
    (original_iff H lt d).symm.trans ((reached_iff H r i d).trans
      (at_unique H _ _ i d (a.nodup_iff.mp (pref_unique t))))
  exact ⟨lt,(eq _).mpr attained,fun d p => cap d ((eq d).mp p)⟩


/-- Any desired order within a disjoint block can be attained by the
    very same primitive swaps. The earlier history R is arbitrary. -/
theorem block_perm {A B : List Nat} (permute : A.Perm B)
    (dis : A.Pairwise (Disjoint H)) (R : List Nat) :
    Reorder H (A ++ R) (B ++ R) := by
  induction permute with
  | nil => exact .same _
  | cons i _ ih => exact .under i (ih (List.pairwise_cons.mp dis).2)
  | swap i j L =>
    have hit := (List.pairwise_cons.mp dis).1 i (by simp)
    exact .swap hit
  | trans p _ a b =>
    exact .trans (a dis) (b (p.pairwise dis (fun d => disj_rev H d)))

theorem change_block {P T : List (List Nat)} {A B : List Nat}
    (layout : Layers H (P ++ A :: T)) (permute : A.Perm B) :
    Reorder H (P ++ A :: T).flatten (P ++ B :: T).flatten := by
  have pair := drop_layers H P _ layout
  rw [Layers] at pair
  rw [List.flatten_append,List.flatten_append,List.flatten_cons,List.flatten_cons]
  exact under_many H _ (block_perm H permute pair.2.1 _)

/-- For example, put an arbitrary selected subcollection of next-layer
    gates first. A new walk realizes the changed ordering, still at the
    original exact cost and with every final supported count unchanged. -/
theorem legal_block_permutation {P T : List (List Nat)} {A B : List Nat}
    (ok : Legal W c) (layout : Layers (moves W) (P ++ A :: T))
    (r : Reorder (moves W) (prefixRev W.len) (P ++ A :: T).flatten)
    (permute : A.Perm B) :
    ∃ V, Legal V c ∧ V.len = W.len ∧
      Runs V (moves W) (P ++ B :: T).flatten ∧
      (∀ u, W.len ≤ u → V.x u = W.x u) ∧
      ∀ D, h (moves V) V.len D = h (moves W) W.len D := by
  obtain ⟨V,hv,len,_,run,fut,ev⟩ :=
    reorder_prefix (.trans r (change_block _ layout permute)) ok (Nat.le_refl _)
  exact ⟨V,hv,len,run,fut,by rw [len]; exact ev⟩

/-- Composition with the candidate's profile-to-walk theorem.
    This has no graph, bound or physical-realizability hypotheses. -/
theorem profile_schedule (P : Profile 9) (existsStable : ∃ x, Stable P x) :
    ∃ (t : Nat) (W V : Walk) (T : List (List Nat)),
      Legal W t ∧ Legal V t ∧ V.len = W.len ∧ V.len ≤ 36 ∧
      Enumerates (HasPair P) (9+t) ∧ score V = score W ∧
      Layers (moves W) T ∧ Reorder (moves W) (prefixRev W.len) T.flatten ∧
      Runs V (moves W) T.flatten ∧ T.flatten.length = V.len ∧
      (∀ a, ∀ family : Fin a → Matching 9, (∀ i, Stable P (family i)) →
          (∀ i j, family i = family j → i = j) → a ≤ score V) := by
  obtain ⟨t,W,ok,short,pairs,fam⟩ := reduction P existsStable
  obtain ⟨T,V,layers,r,_,valid,len,size,run,_,_,eq⟩ := legal_schedule ok
  exact ⟨t,W,V,T,ok,valid,len,by omega,pairs,eq,layers,r,run,size.trans len.symm,
    by rw [eq]; exact fam⟩

#print axioms insert_miss
#print axioms schedule
#print axioms perm
#print axioms legal_schedule
#print axioms exact_height
#print axioms width
#print axioms runs_back
#print axioms layer_shape
#print axioms path_iff
#print axioms reached_iff
#print axioms original_height
#print axioms block_perm
#print axioms legal_block_permutation
#print axioms profile_schedule
end MarriageChain.Grouped.Height
