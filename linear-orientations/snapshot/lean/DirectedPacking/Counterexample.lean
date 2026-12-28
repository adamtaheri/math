import DirectedPacking.Defs

/-!
# The counterexample

For `l ≥ 2` and `k = n + 3` the digraph has a root, six core vertices `0,…,5`, three sources `6,7,8` and `n` more
sources. Every source gets `kl` parallel arcs from the root and nothing else. Every one of the `n` extra
sources sends `l` parallel arcs to every core vertex. The other arcs are in the two tables below.
-/

open Finset

namespace DirectedPacking

/-- Row `v`, column `t`: the number of arcs from core vertex `t` to core vertex `v`. -/
def coreArcs (l : ℕ) : Fin 6 → Fin 6 → ℕ :=
  ![![0,     l, l,     0, 1, 0],
    ![1,     0, l,     l, 0, 0],
    ![l,     0, 0,     l, 0, l - 1],
    ![1,     0, l,     0, l, 0],
    ![l - 1, 0, l,     0, 0, l],
    ![l,     l, l - 1, 0, 0, 0]]

/-- Row `v`, columns `6, 7, 8`: the number of arcs from that source to core vertex `v`. -/
def srcArcs (l : ℕ) : Fin 6 → Fin 3 → ℕ :=
  ![![0,     l - 1, 0],
    ![l - 1, 0,     0],
    ![0,     1,     0],
    ![0,     0,     l - 1],
    ![1,     0,     0],
    ![0,     0,     1]]

/-- Root (`none`), six core vertices, three sources, `n` extra sources. -/
abbrev Vert (n : ℕ) := Option (Fin 6 ⊕ Fin 3 ⊕ Fin n)

/-- The core vertices inside `Vert n`. -/
def core (n : ℕ) : Fin 6 ↪ Vert n := ⟨fun v => some (.inl v), fun a b h => by simpa using h⟩

@[simp] lemma core_apply (n : ℕ) (v : Fin 6) : core n v = some (.inl v) := rfl

/-- The number of arcs from the first vertex to the second. -/
def arcs (l n : ℕ) : Vert n → Vert n → ℕ
  | none, some (.inr _) => (n + 3) * l
  | some (.inl t), some (.inl v) => coreArcs l v t
  | some (.inr (.inl s)), some (.inl v) => srcArcs l v s
  | some (.inr (.inr _)), some (.inl _) => l
  | _, _ => 0

/-! ### From a table of multiplicities to a type of arcs -/

section Table
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The arcs of the digraph with `m t v` arcs from `t` to `v`. -/
abbrev Arc (m : V → V → ℕ) := Σ p : V × V, Fin (m p.1 p.2)

abbrev arcTail (m : V → V → ℕ) (a : Arc m) : V := a.1.1
abbrev arcHead (m : V → V → ℕ) (a : Arc m) : V := a.1.2

lemma mult_univ (m : V → V → ℕ) (t v : V) : mult (arcTail m) (arcHead m) univ t v = m t v := by
  unfold mult
  rw [← Fintype.card_fin (m t v), ← Finset.card_univ (α := Fin (m t v))]
  symm
  apply card_bij (fun j _ => (⟨(t, v), j⟩ : Arc m))
  · intro j _; simp
  · intro a _ b _ h; simpa using h
  · rintro ⟨⟨t', v'⟩, j⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨j, mem_univ _, rfl⟩

omit [Fintype V] in
lemma sum_mult_le {A : Type} [Fintype A] [DecidableEq A] (tail head : A → V) {l : ℕ}
    (F : Fin l → Finset A) (hF : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (t v : V) :
    ∑ i, mult tail head (F i) t v ≤ mult tail head univ t v := by
  unfold mult
  rw [← card_biUnion]
  · apply card_le_card
    intro a ha
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at ha ⊢
    obtain ⟨i, _, h⟩ := ha; exact h
  · intro i _ j _ hij
    exact (hF i j hij).mono (filter_subset _ _) (filter_subset _ _)

end Table

/-! ### The digraph is rooted `(k,l)`-connected -/

/-- What is left when the table for `l + 1` is compared with the table for `l`. -/
def coreStep : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 0]]

def srcStep : Fin 6 → Fin 3 → ℕ :=
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]

lemma coreArcs_add (j : ℕ) (v t : Fin 6) :
    coreArcs (j + 2) v t = coreArcs 2 v t + j * coreStep v t := by
  fin_cases v <;> fin_cases t <;> simp [coreArcs, coreStep] <;> omega

lemma srcArcs_add (j : ℕ) (v : Fin 6) (s : Fin 3) :
    srcArcs (j + 2) v s = srcArcs 2 v s + j * srcStep v s := by
  fin_cases v <;> fin_cases s <;> simp [srcArcs, srcStep] <;> omega

/-- The finite check for `l = 2`, over all sets of core vertices. -/
lemma check_two : ∀ S : Finset (Fin 6), S.Nonempty →
    6 ≤ ∑ t ∈ Sᶜ, min 2 (∑ v ∈ S, coreArcs 2 v t) + ∑ s, min 2 (∑ v ∈ S, srcArcs 2 v s) := by
  decide +kernel

/-- The finite check for the step from `l` to `l + 1`. -/
lemma check_step : ∀ S : Finset (Fin 6), S.Nonempty →
    3 ≤ ∑ t ∈ Sᶜ, min 1 (∑ v ∈ S, coreStep v t) + ∑ s, min 1 (∑ v ∈ S, srcStep v s) := by
  decide +kernel

lemma min_add_mul (j a b : ℕ) : min 2 a + j * min 1 b ≤ min (j + 2) (a + j * b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [mul_zero, Nat.zero_le, inf_of_le_right, add_zero]; omega
  · have h1 : min 1 b = 1 := by omega
    have h2 : j ≤ j * b := Nat.le_mul_of_pos_right _ hb
    rw [h1, mul_one]; omega

lemma check (l : ℕ) (hl : 2 ≤ l) (S : Finset (Fin 6)) (hS : S.Nonempty) :
    3 * l ≤ ∑ t ∈ Sᶜ, min l (∑ v ∈ S, coreArcs l v t) + ∑ s, min l (∑ v ∈ S, srcArcs l v s) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
  have e1 : ∀ t, ∑ v ∈ S, coreArcs (j + 2) v t =
      ∑ v ∈ S, coreArcs 2 v t + j * ∑ v ∈ S, coreStep v t := fun t => by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => coreArcs_add j v t
  have e2 : ∀ s, ∑ v ∈ S, srcArcs (j + 2) v s =
      ∑ v ∈ S, srcArcs 2 v s + j * ∑ v ∈ S, srcStep v s := fun s => by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => srcArcs_add j v s
  simp only [e1, e2]
  have h2 := check_two S hS
  have h1 := Nat.mul_le_mul_left j (check_step S hS)
  have hA := sum_le_sum fun t (_ : t ∈ Sᶜ) =>
    min_add_mul j (∑ v ∈ S, coreArcs 2 v t) (∑ v ∈ S, coreStep v t)
  have hB := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin 3))) =>
    min_add_mul j (∑ v ∈ S, srcArcs 2 v s) (∑ v ∈ S, srcStep v s)
  rw [sum_add_distrib, ← mul_sum] at hA hB
  rw [mul_add] at h1
  omega

theorem arcs_rootedConnected (l n : ℕ) (hl : 2 ≤ l) :
    RootedConnected (arcTail (arcs l n)) (arcHead (arcs l n)) univ none (n + 3) l := by
  apply rootedConnected_of_capped
  simp only [mult_univ]
  intro S hS hr
  by_cases hsrc : ∃ x, some (.inr x) ∈ S
  · -- a source in `S` already brings `kl` arcs from the root
    obtain ⟨x, hx⟩ := hsrc
    have := single_le_sum (f := fun v => arcs l n none v) (fun _ _ => Nat.zero_le _) hx
    exact this.trans (Nat.le_add_right _ _)
  push Not at hsrc
  let T : Finset (Fin 6) := {v | some (.inl v) ∈ S}
  have hST : S = T.map (core n) := by
    ext x
    rcases x with _ | x | x
    · simp [hr]
    · simp [T]
    · simp [hsrc x]
  have hT : T.Nonempty := by rw [hST] at hS; simpa using hS
  have hsum : ∀ f : Vert n → ℕ, ∑ v ∈ S, f v = ∑ v ∈ T, f (some (.inl v)) := by
    intro f; rw [hST, sum_map]; rfl
  have hout : ∀ f : Vert n → ℕ, ∑ t ∈ Sᶜ.erase none, f t =
      ∑ t ∈ Tᶜ, f (some (.inl t)) + (∑ s, f (some (.inr (.inl s))) +
        ∑ e, f (some (.inr (.inr e)))) := by
    intro f
    have h1 : Sᶜ.erase none = univ.filter (fun x => x ≠ none ∧ x ∉ S) := by
      ext x; simp
    have h2 : Tᶜ = univ.filter (fun v => some (.inl v) ∉ S) := by
      ext x; simp [T]
    rw [h1, h2, sum_filter, sum_filter, Fintype.sum_option, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp [hsrc]
  rw [hout]
  simp only [hsum]
  have hc := check l hl T hT
  have he : ∑ _e : Fin n, min l (∑ _v ∈ T, l) = n * l := by
    have : l ≤ T.card * l := Nat.le_mul_of_pos_left _ hT.card_pos
    simp [this]
  simp only [arcs]
  rw [he]
  have : (n + 3) * l = 3 * l + n * l := by ring
  omega

/-! ### It does not split -/

/-- The core arcs with multiplicity `l`. -/
def full : Fin 6 → Fin 6 → Bool :=
  ![![false, true, true, false, false, false], ![false, false, true, true, false, false],
    ![true, false, false, true, false, false], ![false, false, true, false, true, false],
    ![false, false, true, false, false, true], ![true, true, false, false, false, false]]

/-- The third core tail of each core vertex. -/
def third : Fin 6 → Fin 6 := ![4, 0, 5, 0, 0, 2]

/-- The source which sends arcs to each core vertex. -/
def src : Fin 6 → Fin 3 := ![1, 0, 1, 2, 0, 2]

lemma coreArcs_full (l : ℕ) (v t : Fin 6) (h : full v t = true) : coreArcs l v t = l := by
  fin_cases v <;> fin_cases t <;> first | rfl | (exact absurd h (by decide))

lemma coreArcs_zero (l : ℕ) (v t : Fin 6) (h : full v t = false) (h' : t ≠ third v) :
    coreArcs l v t = 0 := by
  fin_cases v <;> fin_cases t <;>
    first | rfl | (exact absurd h (by decide)) | (exact absurd h' (by decide))

lemma srcArcs_zero (l : ℕ) (v : Fin 6) (s : Fin 3) (h : s ≠ src v) : srcArcs l v s = 0 := by
  fin_cases v <;> fin_cases s <;> first | rfl | (exact absurd h (by decide))

lemma sum_row (l : ℕ) (hl : 2 ≤ l) (v : Fin 6) :
    ∑ t, coreArcs l v t + ∑ s, srcArcs l v s = 3 * l := by
  fin_cases v <;> simp [coreArcs, srcArcs, Fin.sum_univ_succ] <;> omega

lemma sum_col (l : ℕ) (hl : 2 ≤ l) (s : Fin 3) : ∑ v, srcArcs l v s = l := by
  fin_cases s <;> simp [srcArcs, Fin.sum_univ_succ] <;> omega

/-- In one class, `b v` says whether core vertex `v` uses its third core tail; otherwise it uses its
source. **The parity claim:** if every source sends exactly one arc to the core and every set of core
vertices has at least three in-neighbours, then an even number of the arcs `4 → 0`, `0 → 1`, `0 → 3` is
used. -/
lemma parity : ∀ b : Fin 6 → Bool, (∀ s, ∑ v, (decide (s = src v) && !b v).toNat = 1) →
    (∀ S : Finset (Fin 6), S.Nonempty →
      3 ≤ ({t ∈ Sᶜ | ∃ v ∈ S, (full v t || (decide (t = third v) && b v)) = true} :
          Finset (Fin 6)).card
        + ({s | ∃ v ∈ S, (decide (s = src v) && !b v) = true} : Finset (Fin 3)).card) →
    2 ∣ (b 0).toNat + (b 1).toNat + (b 3).toNat := by
  decide +kernel

lemma row_three : ∀ (v : Fin 6) (x y : Bool),
    ∑ t, (full v t || (decide (t = third v) && x)).toNat
      + ∑ s, (decide (s = src v) && y).toNat = 3 → y = !x := by
  decide +kernel

/-- If `l` rows of zeros and ones have column sums at most `c`, row sums at least `3`, and `c` has sum
`3l`, then all these bounds are equalities. -/
lemma tight {T : Type} [Fintype T] (l : ℕ) (y : Fin l → T → ℕ) (c : T → ℕ)
    (h1 : ∀ t, ∑ i, y i t ≤ c t) (h2 : ∀ i, 3 ≤ ∑ t, y i t) (h3 : ∑ t, c t = 3 * l) :
    (∀ t, ∑ i, y i t = c t) ∧ ∀ i, ∑ t, y i t = 3 := by
  have hA : ∑ t, ∑ i, y i t ≤ ∑ t, c t := sum_le_sum fun t _ => h1 t
  have hB : ∑ _i : Fin l, 3 ≤ ∑ i, ∑ t, y i t := sum_le_sum fun i _ => h2 i
  have hC : ∑ _i : Fin l, 3 = 3 * l := by simp [mul_comm]
  have hD := sum_comm (s := (univ : Finset T)) (t := (univ : Finset (Fin l))) (f := fun t i => y i t)
  constructor
  · intro t
    exact (sum_eq_sum_iff_of_le fun t _ => h1 t).1 (by omega) t (mem_univ _)
  · intro i
    exact ((sum_eq_sum_iff_of_le fun i _ => h2 i).1 (by omega) i (mem_univ _)).symm

/-- `l` classes whose core parts obey the tables and give every set of core vertices three
in-neighbours do not exist. -/
lemma no_classes (l : ℕ) (hl : 2 ≤ l) (P : Fin l → Fin 6 → Fin 6 → Bool)
    (Q : Fin l → Fin 6 → Fin 3 → Bool)
    (hP : ∀ v t, ∑ i, (P i v t).toNat ≤ coreArcs l v t)
    (hQ : ∀ v s, ∑ i, (Q i v s).toNat ≤ srcArcs l v s)
    (h : ∀ i, ∀ S : Finset (Fin 6), S.Nonempty →
      3 ≤ ({t ∈ Sᶜ | ∃ v ∈ S, P i v t = true} : Finset (Fin 6)).card
        + ({s | ∃ v ∈ S, Q i v s = true} : Finset (Fin 3)).card) : False := by
  classical
  -- every row of every class has exactly three ones, and all arcs are used
  have hrow : ∀ i v, 3 ≤ ∑ x : Fin 6 ⊕ Fin 3, (Sum.elim (P i v) (Q i v) x).toNat := by
    intro i v
    refine (h i {v} (singleton_nonempty v)).trans ?_
    rw [Fintype.sum_sum_type, card_filter, card_filter]
    refine Nat.add_le_add ?_ ?_
    · refine (sum_le_sum_of_subset (subset_univ _)).trans (sum_le_sum fun t _ => ?_)
      cases hh : P i v t <;> simp [hh]
    · refine sum_le_sum fun t _ => ?_
      cases hh : Q i v t <;> simp [hh]
  have ht : ∀ v, _ := fun v => tight l (fun i x => (Sum.elim (P i v) (Q i v) x).toNat)
    (Sum.elim (coreArcs l v) (srcArcs l v))
    (by rintro (t | s); exacts [hP v t, hQ v s]) (fun i => hrow i v)
    (by rw [Fintype.sum_sum_type]; exact sum_row l hl v)
  -- the shape of a class
  have hP' : ∀ i v t, P i v t = (full v t || (decide (t = third v) && P i v (third v))) := by
    intro i v t
    cases hf : full v t
    · by_cases hth : t = third v
      · subst hth; simp
      · have h0 := hP v t
        rw [coreArcs_zero l v t hf hth, Nat.le_zero, sum_eq_zero_iff] at h0
        have := h0 i (mem_univ _)
        simpa [hth] using this
    · have h1 : ∑ j, (P j v t).toNat = coreArcs l v t := (ht v).1 (.inl t)
      rw [coreArcs_full l v t hf] at h1
      have h2 : ∑ j : Fin l, (P j v t).toNat = ∑ _j : Fin l, 1 := by simpa using h1
      have h3 := (sum_eq_sum_iff_of_le fun j _ => Bool.toNat_le (P j v t)).1 h2 i (mem_univ _)
      simpa using h3
  have hQ' : ∀ i v s, Q i v s = (decide (s = src v) && !P i v (third v)) := by
    intro i v s
    have hz : ∀ s, Q i v s = (decide (s = src v) && Q i v (src v)) := by
      intro s
      by_cases hs : s = src v
      · subst hs; simp
      · have h0 := hQ v s
        rw [srcArcs_zero l v s hs, Nat.le_zero, sum_eq_zero_iff] at h0
        have := h0 i (mem_univ _)
        simpa [hs] using this
    have h3 := (ht v).2 i
    rw [Fintype.sum_sum_type] at h3
    simp only [Sum.elim_inl, Sum.elim_inr] at h3
    rw [sum_congr rfl fun t _ => congrArg Bool.toNat (hP' i v t),
      sum_congr rfl fun s _ => congrArg Bool.toNat (hz s)] at h3
    rw [hz, row_three v _ _ h3]
  -- in every class every source sends exactly one arc to the core
  have hone : ∀ i s, ∑ v, (Q i v s).toNat = 1 := by
    have hge : ∀ i s, 1 ≤ ∑ v, (Q i v s).toNat := by
      intro i s
      have h1 := h i univ univ_nonempty
      have h2 : ({s | ∃ v ∈ univ, Q i v s = true} : Finset (Fin 3)) = univ := by
        apply eq_univ_of_card
        apply le_antisymm (card_le_univ _)
        simpa using h1
      have h3 : s ∈ ({s | ∃ v ∈ univ, Q i v s = true} : Finset (Fin 3)) := by
        rw [h2]; exact mem_univ s
      rw [mem_filter] at h3
      obtain ⟨v, _, hv⟩ := h3.2
      have h4 := single_le_sum (f := fun v => (Q i v s).toNat) (fun _ _ => Nat.zero_le _) (mem_univ v)
      simpa [hv] using h4
    intro i s
    have h1 : ∑ i, ∑ v, (Q i v s).toNat = l := by
      rw [sum_comm]
      refine Eq.trans ?_ (sum_col l hl s)
      exact sum_congr rfl fun v _ => (ht v).1 (.inr s)
    have h2 : ∑ _i : Fin l, 1 = ∑ i, ∑ v, (Q i v s).toNat := by simp [h1]
    exact ((sum_eq_sum_iff_of_le fun i _ => hge i s).1 h2 i (mem_univ _)).symm
  -- the parity claim for each class
  have hpar : ∀ i, 2 ∣ (P i 0 4).toNat + (P i 1 0).toNat + (P i 3 0).toNat := by
    intro i
    refine parity (fun v => P i v (third v)) (fun s => ?_) fun S hS => ?_
    · rw [← hone i s]; exact sum_congr rfl fun v _ => by rw [hQ' i v s]
    refine (h i S hS).trans (le_of_eq ?_)
    congr 2
    · exact filter_congr fun t _ => exists_congr fun v => and_congr_right fun _ => by rw [← hP' i v t]
    · exact filter_congr fun t _ => exists_congr fun v => and_congr_right fun _ => by rw [← hQ' i v t]
  have hdvd := dvd_sum fun i (_ : i ∈ (univ : Finset (Fin l))) => hpar i
  rw [sum_add_distrib, sum_add_distrib] at hdvd
  have e0 : ∑ i, (P i 0 4).toNat = 1 := (ht 0).1 (.inl 4)
  have e1 : ∑ i, (P i 1 0).toNat = 1 := (ht 1).1 (.inl 0)
  have e3 : ∑ i, (P i 3 0).toNat = 1 := (ht 3).1 (.inl 0)
  rw [e0, e1, e3] at hdvd
  omega

theorem arcs_not_splits (l n : ℕ) (hl : 2 ≤ l) :
    ¬ Splits (arcTail (arcs l n)) (arcHead (arcs l n)) none (n + 3) l := by
  rintro ⟨F, hdis, hF⟩
  let x := fun i t v => mult (arcTail (arcs l n)) (arcHead (arcs l n)) (F i) t v
  have hx : ∀ t v, ∑ i, x i t v ≤ arcs l n t v := fun t v =>
    (sum_mult_le _ _ F hdis t v).trans (mult_univ _ t v).le
  have hbool : ∀ y : ℕ, (decide (0 < y)).toNat ≤ y := by
    intro y; rcases Nat.eq_zero_or_pos y with rfl | h
    · simp
    · exact (Bool.toNat_le _).trans h
  refine no_classes l hl (fun i v t => decide (0 < x i (some (.inl t)) (some (.inl v))))
    (fun i v s => decide (0 < x i (some (.inr (.inl s))) (some (.inl v))))
    (fun v t => (sum_le_sum fun i _ => hbool _).trans (hx _ _))
    (fun v s => (sum_le_sum fun i _ => hbool _).trans (hx _ _)) ?_
  intro i S hS
  have h0 : ∀ v ∈ S.map (core n), x i none v = 0 := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_map.1 hv
    have h1 := hx none (core n w)
    have h2 : x i none (core n w) ≤ ∑ i, x i none (core n w) :=
      single_le_sum (f := fun i => x i none (core n w)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h3 : arcs l n none (core n w) = 0 := rfl
    omega
  have h1 := (hF i).card_inNeighbours (S.map (core n)) (by simpa using hS) (by simp) h0
  rw [card_filter] at h1
  have h2 : ∑ t ∈ (S.map (core n))ᶜ, (if ∃ v ∈ S.map (core n), 0 < x i t v then 1 else 0) ≤
      ∑ t ∈ Sᶜ, (if ∃ v ∈ S, 0 < x i (some (.inl t)) (some (.inl v)) then 1 else 0) +
      ∑ s, (if ∃ v ∈ S, 0 < x i (some (.inr (.inl s))) (some (.inl v)) then 1 else 0) + n := by
    have e1 : (S.map (core n))ᶜ = univ.filter (fun x => x ∉ S.map (core n)) := by ext x; simp
    have e2 : Sᶜ = univ.filter (fun x => x ∉ S) := by ext x; simp
    rw [e1, e2, sum_filter, sum_filter, Fintype.sum_option, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have h3 : (if none ∉ S.map (core n) then (if ∃ v ∈ S.map (core n), 0 < x i none v then 1 else 0) else 0)
        = 0 := by
      have : ¬ ∃ v ∈ S.map (core n), 0 < x i none v := by
        rintro ⟨v, hv, hpos⟩; have := h0 v hv; omega
      rw [ite_eq_right this, ite_self]
    have h4 : ∀ f : Fin n → Prop, ∀ [DecidablePred f], ∑ e, (if f e then 1 else 0) ≤ n := by
      intro f _
      rw [← card_filter]
      exact (card_filter_le _ _).trans (by simp)
    rw [h3, zero_add, add_assoc]
    refine Nat.add_le_add (le_of_eq ?_) (Nat.add_le_add (le_of_eq ?_) ?_)
    · refine sum_congr rfl fun t _ => ?_
      simp
    · refine sum_congr rfl fun t _ => ?_
      simp
    · refine le_trans (sum_le_sum fun e _ => ?_) (h4 (fun e => ∃ v ∈ S.map (core n),
        0 < x i (some (.inr (.inr e))) v))
      split_ifs <;> simp
  have h5 := h1.trans h2
  rw [card_filter, card_filter]
  simp only [decide_eq_true_eq]
  omega

end DirectedPacking
