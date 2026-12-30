import Root

/-!
# Realizing every legal walk

Rank visited partners by first meeting, forward for men and backward for
women. Append all unvisited partners in index order. A consistent cut can
stop different men at different times, provided every exchange puts all
participants on the same side. Such cuts give stable perfect matchings.
-/
namespace MarriageChain.Nine
open Classical
noncomputable section

/-- Record the first time at which i and w met, or length+1 if never. -/
def Occurs (W : Walk) (i w : Fin 9) (k : Nat) :=
  k = W.len+1 ∨ k ≤ W.len ∧ W.x k i = w

theorem earliest (W : Walk) (i w : Fin 9) :
    ∃ t, Occurs W i w t ∧ ∀ u, Occurs W i w u → t ≤ u :=
  leastNat (Occurs W i w) id ⟨_,Or.inl rfl⟩

def time (W : Walk) (i w : Fin 9) := choose (earliest W i w)
def rev (W : Walk) (i w : Fin 9) :=
  if time W i w ≤ W.len then W.len - time W i w else W.len+1

def profile (W : Walk) : Profile 9 where
  men i w := 9 * time W i w + w.val
  women w i := 9 * rev W i w + i.val
  strictM i a b eq := Fin.ext (by omega)
  strictW w a b eq := Fin.ext (by omega)

variable {W : Walk} {t : Nat} (L : Legal W t)
variable {i j w : Fin 9} {a b k : Nat}

theorem at_time (ht : time W i w ≤ W.len) : W.x (time W i w) i = w := by
  have seen : Occurs W i w (time W i w) := (choose_spec (earliest W i w)).1
  exact (seen.resolve_left (by omega)).2

theorem met (i : Fin 9) (hk : k ≤ W.len) : time W i (W.x k i) ≤ k :=
  (choose_spec (earliest W i (W.x k i))).2 k (Or.inr ⟨hk,rfl⟩)

theorem met_eq (ha : a ≤ W.len) (hb : b ≤ W.len)
    (e : time W i (W.x a i) = time W i (W.x b i)) : W.x a i = W.x b i := by
  have h := at_time (Nat.le_trans (met i ha) ha)
  rw [e] at h
  exact h.symm.trans (at_time (Nat.le_trans (met i hb) hb))

include L

theorem first_new (hk : k < W.len) (step : moves W k i) :
    time W i (W.x (k+1) i) = k+1 := by
  have le := met (k := k+1) i hk
  have nle : ¬ time W i (W.x (k+1) i) ≤ k :=
    fun early => L.fresh k hk i step _ early (at_time (Nat.le_trans le hk))
  omega

theorem chronological (i : Fin 9) (ab : a ≤ b) (hb : b ≤ W.len) :
    time W i (W.x a i) ≤ time W i (W.x b i) := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases act : moves W b i
    · rw [first_new L hb act]
      exact Nat.le_trans (met i (by omega : a ≤ W.len)) ab
    · by_cases eq : a = b+1
      · rw [eq]; exact Nat.le_refl _
      · have e : W.x b i = W.x (b+1) i := Classical.byContradiction act
        rw [← e]
        exact ih (by omega) (by omega)

theorem men_order (i : Fin 9) (ab : a ≤ b) (hb : b ≤ W.len) :
    rank (profile W) (W.x a) i ≤ rank (profile W) (W.x b) i := by
  have le := chronological L i ab hb
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · unfold rank
    rw [met_eq (by omega) hb eq]
    exact Nat.le_refl _
  · change 9 * time W i (W.x a i) + (W.x a i).val ≤
        9 * time W i (W.x b i) + (W.x b i).val
    omega

/-- If two men hold the same woman at different times, the later man's
    first encounter with her comes strictly after the earlier observation. -/
theorem later (ab : a ≤ b) (hb : b ≤ W.len) (e : W.x a i = W.x b j) (ne : i ≠ j) :
    a < time W j (W.x b j) := by
  apply Nat.lt_of_not_ge
  intro early
  have seen := at_time (Nat.le_trans (met j hb) hb)
  have first := chronological L j early (Nat.le_trans ab hb)
  rw [seen] at first
  have same := met_eq (Nat.le_trans ab hb) hb (Nat.le_antisymm (chronological L j ab hb) first)
  exact ne ((L.permutations a).1 _ _ (e.trans same.symm))

omit L in
theorem man_wants (ha : a ≤ W.len)
    (wants : (profile W).men i w < (profile W).men i (W.x a i)) :
    time W i w ≤ a := by
  have le := met i ha
  change 9 * time W i w + w.val < 9 * time W i (W.x a i) + (W.x a i).val at wants
  omega

theorem woman_wants (ha : a ≤ W.len) (seen : time W i (W.x a j) ≤ W.len)
    (wants : (profile W).women (W.x a j) i < (profile W).women (W.x a j) j) :
    a < time W i (W.x a j) := by
  have ne : i ≠ j := by
    rintro rfl
    exact Nat.lt_irrefl _ wants
  apply Nat.lt_of_not_ge
  intro early
  have lt := later L early ha (at_time seen) ne
  change 9 * rev W i (W.x a j) + i.val < 9 * rev W j (W.x a j) + j.val at wants
  have present := met j ha
  unfold rev at wants
  rw [if_pos seen,if_pos (Nat.le_trans (met j ha) ha)] at wants
  omega


/-- No exchange is split between two sides of a cut. -/
structure Consistent (W : Walk) (c : Fin 9 → Nat) : Prop where
  bounded : ∀ i, c i ≤ W.len
  sync : ∀ k, k < W.len → ∀ i j, moves W k i → moves W k j → c i ≤ k → c j ≤ k

def stopped (W : Walk) (c : Fin 9 → Nat) : Matching 9 := fun i => W.x (c i) i

variable {c : Fin 9 → Nat} (C : Consistent W c)
include C

/-- Follow a woman forward from one man's cut. Every later holder must
    already have stopped strictly before that observation. -/
theorem propagation (i : Fin 9) (lo : c i ≤ k) (hi : k ≤ W.len)
    (eq : W.x (c i) i = W.x k j) : c j ≤ k ∧ (c i < k → c j < k) := by
  induction k generalizing j with
  | zero =>
    have h : c i = 0 := by omega
    rw [h] at eq
    have e := (L.permutations 0).1 _ _ eq
    subst j
    omega
  | succ k ih =>
    by_cases last : c i = k+1
    · rw [last] at eq
      have e := (L.permutations (k+1)).1 _ _ eq
      subst j
      omega
    obtain ⟨a,ha⟩ := (L.permutations k).2 (W.x (k+1) j)
    have le := (ih (j:=a) (by omega) (by omega) (eq.trans ha.symm)).1
    have hj : c j ≤ k := by
      by_cases aj : a = j
      · exact aj ▸ le
      have ma : moves W k a :=
        fun e => aj ((L.permutations (k+1)).1 _ _ (e.symm.trans ha))
      have mj : moves W k j :=
        fun e => aj ((L.permutations k).1 _ _ (ha.trans e.symm))
      exact C.sync k hi a j ma mj le
    omega

theorem cut_stable : Stable (profile W) (stopped W c) := by
  have no (i j) (lt : c i < c j) (eq : stopped W c i = stopped W c j) : False :=
    Nat.lt_irrefl _ ((propagation L C i (Nat.le_of_lt lt) (C.bounded j) eq).2 lt)
  have inj (i j) (eq : stopped W c i = stopped W c j) : i = j := by
    have n1 : ¬ c i < c j := fun h => no i j h eq
    have n2 : ¬ c j < c i := fun h => no j i h eq.symm
    have e : c i = c j := by omega
    unfold stopped at eq
    rw [e] at eq
    exact (L.permutations _).1 i j eq
  refine ⟨⟨inj,onto_of_one inj⟩,?_⟩
  intro i j
  rintro ⟨wants,accepts⟩
  have le : time W i (W.x (c j) j) ≤ c i := man_wants (C.bounded i) wants
  have seen := Nat.le_trans le (C.bounded i)
  have lt := woman_wants L (C.bounded j) seen accepts
  have contra := (propagation L C j (Nat.le_of_lt lt) seen (at_time seen).symm).2 lt
  exact Nat.not_lt_of_ge le contra

omit C in
theorem walk_stable (hk : k ≤ W.len) : Stable (profile W) (W.x k) :=
  cut_stable L (c:=fun _ => k) ⟨fun _ => hk,fun _ _ _ _ _ _ h => h⟩


omit C L

/-- Every number below the recurrence value names a filter. The predicate
    Z specifies arbitrary values on the unused suffix, including its boundary. -/
theorem index_onto {H : Nat → Domain 9} {D : Domain 9} {r : Nat}
    (lt : r < h H k D) (Z : Nat → Prop) :
    ∃ S, Fits H S k D ∧ index H S k D = r ∧ ∀ j, k ≤ j → (S j ↔ Z j) := by
  induction k generalizing D r Z with
  | zero =>
    rw [h] at lt
    exact ⟨Z,by intro k hk; omega,by rw [index]; omega,fun _ _ => Iff.rfl⟩
  | succ k ih =>
    rw [h] at lt
    by_cases small : r < h H k (avoid D (H k))
    · obtain ⟨S,fit,code,tail⟩ := ih small (fun j => j ≠ k ∧ Z j)
      have neg : ¬ S k := fun hs => ((tail k (Nat.le_refl _)).mp hs).1 rfl
      refine ⟨S,?_,by rw [index,if_neg neg,code],?_⟩
      · intro a ha sa i hi
        have ne : a ≠ k := by rintro rfl; contradiction
        obtain ⟨⟨inD,miss⟩,next⟩ := fit a (by omega) sa i hi
        refine ⟨inD,?_⟩
        intro j aj hj hit
        by_cases last : j = k
        · exact False.elim (miss (last ▸ hit))
        exact next j aj (by omega) hit
      · intro j hj
        rw [tail j (by omega)]
        exact and_iff_right (by omega : j ≠ k)
    · have inc : includes D (H k) := by
        apply Classical.byContradiction
        intro hne
        rw [if_neg hne] at lt
        omega
      rw [if_pos inc] at lt
      have rest : r - h H k (avoid D (H k)) < h H k D := by omega
      obtain ⟨S,fit,code,tail⟩ := ih rest (fun j => j = k ∨ Z j)
      have pos : S k := (tail k (Nat.le_refl _)).mpr (.inl rfl)
      refine ⟨S,?_,by rw [index,if_pos pos,code]; omega,?_⟩
      · intro a ha sa i hi
        by_cases last : a = k
        · subst a
          exact ⟨inc i hi,fun j aj hj => by omega⟩
        obtain ⟨inD,next⟩ := fit a (by omega) sa i hi
        refine ⟨inD,?_⟩
        intro j aj hj hit
        by_cases final : j = k
        · exact final.symm ▸ pos
        exact next j aj (by omega) hit
      · intro j hj
        rw [tail j (by omega)]
        exact or_iff_right (by omega : j ≠ k)

def FilterOK (W : Walk) (S : Nat → Prop) := Fits (moves W) S W.len (fun _ => True)

variable {S T : Nat → Prop}

/-- Stop each man just before his first omitted exchange, if any. -/
theorem stop_time (fit : FilterOK W S) (i : Fin 9) :
    ∃ a, a ≤ W.len ∧ ∀ k, k < W.len → moves W k i → (S k ↔ a ≤ k) := by
  let p := fun k => k = W.len ∨ k < W.len ∧ moves W k i ∧ S k
  obtain ⟨a,ok,least⟩ := leastNat p id ⟨_,Or.inl rfl⟩
  refine ⟨a,least W.len (Or.inl rfl),?_⟩
  intro k hk step
  constructor
  · exact fun sk => least k (Or.inr ⟨hk,step,sk⟩)
  · intro le
    rcases ok with last | ⟨ha,m,sa⟩
    · omega
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact sa
    exact (fit a ha sa i m).2 k lt hk step

def stop (fit : FilterOK W S) (i : Fin 9) := choose (stop_time fit i)

theorem stop_le (fit : FilterOK W S) (i : Fin 9) : stop fit i ≤ W.len :=
  (choose_spec (stop_time fit i)).1

theorem stop_side (fit : FilterOK W S) (hk : k < W.len) (m : moves W k i) :
    S k ↔ stop fit i ≤ k := (choose_spec (stop_time fit i)).2 _ hk m

theorem consistent_stop (fit : FilterOK W S) : Consistent W (stop fit) :=
  ⟨stop_le fit,fun _ hk _ _ mi mj h => (stop_side fit hk mj).mp ((stop_side fit hk mi).mpr h)⟩


include L

/-- A participating man's stopped partner determines which side of the
    exchange he stopped on. Freshness forbids returning across that cut. -/
theorem stop_decode (fit : FilterOK W S) (hk : k < W.len) (m : moves W k i) :
    S k ↔ time W i (stopped W (stop fit) i) ≤ k := by
  rw [stop_side fit hk m]
  unfold stopped
  constructor
  · exact fun le => Nat.le_trans (met i (stop_le fit i)) le
  · intro le
    apply Nat.le_of_not_lt
    intro lt
    have q := chronological L i (show k+1 ≤ stop fit i from lt) (stop_le fit i)
    rw [first_new L hk m] at q
    omega

theorem decode (s : FilterOK W S) (u : FilterOK W T)
    (eq : stopped W (stop s) = stopped W (stop u)) (hk : k < W.len) : S k ↔ T k := by
  obtain ⟨m,hm,_,f,_,_,diff⟩ := L.cycles k hk
  let i : Fin m := ⟨0,by omega⟩
  have step : moves W k (f i) := (diff _).mpr ⟨i,rfl⟩
  rw [stop_decode L s hk step,stop_decode L u hk step,eq]

/-- A legal walk gives at least its recurrence score in actual stable
    perfect matchings of a single complete strict profile. -/
theorem realize :
    ∃ family : Fin (score W) → Matching 9, (∀ i, Stable (profile W) (family i)) ∧
      (∀ i j, family i = family j → i = j) := by
  have avail (r : Fin (score W)) :
      ∃ S, FilterOK W S ∧ index (moves W) S W.len (fun _ => True) = r.val ∧
        ∀ j, W.len ≤ j → (S j ↔ False) :=
    index_onto r.isLt (fun _ => False)
  let F r := choose (avail r)
  have fit (r) : FilterOK W (F r) := (choose_spec (avail r)).1
  let family r := stopped W (stop (fit r))
  refine ⟨family,fun r => cut_stable L (consistent_stop (fit r)),?_⟩
  intro r s eq
  have same : F r = F s := by
    funext j
    apply propext
    rcases Nat.lt_or_ge j W.len with lt | ge
    · exact decode L (fit r) (fit s) eq lt
    · exact ((choose_spec (avail r)).2.2 j ge).trans ((choose_spec (avail s)).2.2 j ge).symm
  exact Fin.ext (((choose_spec (avail r)).2.1).symm.trans
    ((congrArg (fun S => index (moves W) S W.len (fun _ => True)) same).trans
      (choose_spec (avail s)).2.1))

omit L in
theorem iff_walk_bounds (b : Nat) : Upper b ↔ ∀ t, t ≤ 72 → WalkBound t b := by
  constructor
  · intro up t _ W legal
    obtain ⟨family,good,one⟩ := realize legal
    exact up _ _ family good one
  · intro all
    have h := three_cases (fun t le => all t (by omega)) (all 71 (by omega)) (all 72 (by omega))
    simpa using h


/- Exact realization, including the partner count. -/

omit L in
theorem first_choice (W : Walk) (x : Matching 9) : Below (profile W) (W.x 0) x := by
  intro i
  have z : time W i (W.x 0 i) = 0 := Nat.eq_zero_of_le_zero (met i (Nat.zero_le W.len))
  by_cases early : time W i (x i) = 0
  · have e := at_time (show time W i (x i) ≤ W.len by omega)
    rw [early] at e
    unfold rank
    rw [e]
    exact Nat.le_refl _
  · change 9 * time W i (W.x 0 i) + (W.x 0 i).val ≤ 9 * time W i (x i) + (x i).val
    omega

/-- Unvisited partners cannot be paired in any stable matching. The woman
    would prefer her initial partner, who ranks her first. -/
theorem seen_stable {x : Matching 9} (sx : Stable (profile W) x) (j : Fin 9) :
    time W j (x j) ≤ W.len := by
  obtain ⟨i,e⟩ := (L.permutations 0).2 (x j)
  have h := opposite sx (first_choice W x) e
  rw [e] at h
  have v : time W i (x j) ≤ W.len := by
    rw [← e]
    exact Nat.le_trans (met i (Nat.zero_le _)) (Nat.zero_le _)
  change 9 * rev W j (x j) + j.val ≤ 9 * rev W i (x j) + i.val at h
  apply Classical.byContradiction
  intro outside
  unfold rev at h
  rw [if_neg outside,if_pos v] at h
  omega

theorem last_choice {x : Matching 9} (sx : Stable (profile W) x) :
    Below (profile W) x (W.x W.len) := by
  intro i
  have early := seen_stable L sx i
  have le := men_order L i early (Nat.le_refl W.len)
  unfold rank at *
  rw [at_time early] at le
  exact le

/-- Every stable matching between two successive permutations uses only
    the old or the new partner in each position. -/
theorem endpoints (hk : k < W.len) {y : Matching 9} (sy : Stable (profile W) y)
    (lo : Below (profile W) (W.x k) y) (hi : Below (profile W) y (W.x (k+1))) (i : Fin 9) :
    y i = W.x k i ∨ y i = W.x (k+1) i := by
  have seen := seen_stable L sy i
  rcases Nat.lt_or_ge k (time W i (y i)) with gt | le
  · have ord := men_order L i (show k+1 ≤ time W i (y i) from gt) seen
    unfold rank at ord
    rw [at_time seen] at ord
    exact Or.inr ((profile W).strictM _ _ _ (Nat.le_antisymm (hi i) ord))
  · have ord := men_order L i le (Nat.le_of_lt hk)
    unfold rank at ord
    rw [at_time seen] at ord
    exact Or.inl ((profile W).strictM _ _ _ (Nat.le_antisymm ord (lo i)))

omit L

theorem cycle_propagation {m : Nat} (Q : Fin m → Prop)
    (push : ∀ i, Q i → Q (next i)) (s : Fin m) (start : Q s) : ∀ i, Q i := by
  have forward (a : Fin m) (h : Q a) (b : Nat) (ab : a.val ≤ b) (hb : b < m) :
      Q ⟨b,hb⟩ := by
    induction b with
    | zero =>
      rw [show (⟨0,hb⟩ : Fin m) = a by apply Fin.ext; dsimp; omega]
      exact h
    | succ b ih =>
      by_cases e : a.val = b+1
      · rw [show (⟨b+1,hb⟩ : Fin m) = a from Fin.ext e.symm]
        exact h
      have u := push ⟨b,by omega⟩ (ih (by omega) (by omega))
      have step : next (⟨b,by omega⟩ : Fin m) = ⟨b+1,hb⟩ := by
        unfold next
        rw [dif_pos hb]
      rw [step] at u
      exact u
  have pos := s.isLt
  let last : Fin m := ⟨m-1,by omega⟩
  have q := push last (forward s start (m-1) (by omega) last.isLt)
  have wrap : next last = ⟨0,by omega⟩ := by
    unfold next
    rw [dif_neg (by dsimp [last]; omega)]
  rw [wrap] at q
  exact fun i => forward _ q i.val (Nat.zero_le _) i.isLt

/-- A perfect mixture of the endpoints of a single cycle is an endpoint. -/
theorem rigid {x y z : Matching 9} (cyc : SingleCycle x z) (perf : Perfect y)
    (sides : ∀ i, y i = x i ∨ y i = z i) : y = x ∨ y = z := by
  obtain ⟨m,hm,_,f,one,step,active⟩ := cyc
  by_cases all : ∀ i, y i = x i
  · exact Or.inl (funext all)
  right
  have diff : ∃ i, y i ≠ x i := by
    apply Classical.byContradiction
    intro none
    exact all (fun i => Classical.byContradiction (fun ne => none ⟨i,ne⟩))
  obtain ⟨i,ne⟩ := diff
  have eq := (sides i).resolve_left ne
  obtain ⟨s,rfl⟩ := (active i).mp (fun e => ne (eq.trans e.symm))
  let Q := fun a => y (f a) = z (f a)
  have push (a) (h : Q a) : Q (next a) := by
    apply (sides (f (next a))).resolve_left
    intro old
    have same := perf.1 _ _ (h.trans ((step a).trans old.symm))
    have no := (active (f a)).mpr ⟨a,rfl⟩
    exact no ((congrArg x same).trans (step a).symm)
  funext j
  by_cases fixed : x j = z j
  · exact (sides j).elim (fun e => e.trans fixed) id
  · obtain ⟨r,rfl⟩ := (active j).mp fixed
    exact cycle_propagation Q push s eq r


def realizedChain (L : Legal W t) : Chain (profile W) where
  len := W.len
  atIndex := W.x
  member := fun _ hk => walk_stable L hk
  least := fun x _ => first_choice W x
  greatest := fun _ sx => last_choice L sx
  ordered := fun _ _ le hb i => men_order L i le hb
  cover := fun k hk _ sy lo hi =>
    rigid (L.cycles k hk) sy.1 (endpoints L hk sy lo hi)

theorem same_changes (L : Legal W t) {k : Nat} (hk : k < W.len) :
    Changed (realizedChain L) k = moves W k := by
  funext i
  apply propext
  change rank (profile W) (W.x k) i < rank (profile W) (W.x (k+1)) i ↔
    W.x k i ≠ W.x (k+1) i
  constructor
  · intro lt eq
    unfold rank at lt
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  · intro ne
    exact Nat.lt_of_le_of_ne (men_order L i (by omega) hk)
      (fun e => ne ((profile W).strictM i _ _ e))

theorem same_cost (L : Legal W t) : Participation (realizedChain L) = incidence W := by
  funext p
  apply propext
  change (p.2 < W.len ∧ Changed (realizedChain L) p.2 p.1) ↔
    (p.2 < W.len ∧ moves W p.2 p.1)
  constructor <;> rintro ⟨lt,change⟩ <;> rw [same_changes L lt] at * <;> exact ⟨lt,change⟩

theorem same_score (L : Legal W t) : fullCount (realizedChain L) = score W :=
  score_congr (t:=W.len) (fun _ hk => same_changes L hk) _

/-- Exact realization in both statistics. -/
theorem exact_realization (L : Legal W t) :
    Enumerates (HasPair (profile W)) (9+t) ∧
    Enumerates (Stable (profile W)) (score W) := by
  constructor
  · have cost : Enumerates (Participation (realizedChain L)) t := by
      rw [same_cost L]
      exact L.exactCost
    exact size_pairs (realizedChain L) cost
  · obtain ⟨a,size⟩ := finite_stable (profile W)
    obtain ⟨family,ok,one⟩ := realize L
    have lower := into_enum size family ok one
    have upper : a ≤ score W := by
      obtain ⟨g,good,inj,_⟩ := size
      rw [← same_score L]
      exact family_le (realizedChain L) g good inj
    rw [← Nat.le_antisymm upper lower]
    exact size

/-- Equality of the two optimization problems at *every* pair count. -/
theorem iff_at_pairs (t b : Nat) :
    (∀ (P : Profile 9), Enumerates (HasPair P) (9+t) →
      ∀ a, ∀ family : Fin a → Matching 9, (∀ i, Stable P (family i)) →
        (∀ i j, family i = family j → i = j) → a ≤ b) ↔ WalkBound t b := by
  constructor
  · intro up W L
    obtain ⟨pairs,family,ok,one,_⟩ := exact_realization L
    exact up _ pairs _ family ok one
  · exact fun _ _ pairs _ => bound_at_pairs (by assumption) pairs

/-- A walk attaining b together with upper bounds for all costs certifies
    the exact optimum. No numerical walk bounds are supplied in this file. -/
theorem exact_maximum {b : Nat} (all : ∀ k, k ≤ 72 → WalkBound k b)
    (L : Legal W t) (hit : score W = b) :
    Upper b ∧ ∃ P : Profile 9, Enumerates (Stable P) b := by
  refine ⟨(iff_walk_bounds b).mpr all,profile W,?_⟩
  rw [←hit]
  exact (exact_realization L).2

#print axioms cut_stable
#print axioms index_onto
#print axioms realize
#print axioms iff_walk_bounds
#print axioms exact_realization
#print axioms iff_at_pairs
#print axioms exact_maximum

end
end MarriageChain.Nine
