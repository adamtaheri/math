import Model

/-!
# Checking a forbidden-path witness

The checker uses only lists, natural-number comparisons and an optional
list of edge labels. It accepts either orientation of each stored edge.
-/

namespace Rainbow6.Charge.Cert

/-- Bounds and distinctness of a list of indices. -/
private def indices (n : Nat) : List Nat → Bool
  | [] => true
  | i :: is => (i+1).ble n && !(is.contains i) && indices n is

/-- Find the label of an undirected edge. -/
private def lookup (i j : Nat) : List Edge → Option Nat
  | [] => none
  | (a,b,r) :: es =>
    if (i == a && j == b) || (i == b && j == a) then some r else lookup i j es

/-- Read the labels along a walk, failing at any missing edge. -/
private def readLabels (es : List Edge) (i : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | j :: js =>
    match lookup i j es with
    | none => none
    | some r =>
      match readLabels es j js with
      | none => none
      | some rs => some (r :: rs)

/-- True only for a rainbow path on seven vertices, or on `b.len + 1`
vertices beginning at vertex zero. -/
def bad (b : Config) (s : State) (vs : List Nat) : Bool :=
  match vs with
  | [] => false
  | i :: is =>
    (is.length == 6 || (i == 0 && is.length == b.len)) &&
      indices s.n (i :: is) &&
      match readLabels s.es i is with
      | none => false
      | some rs => indices s.k rs

private lemma indices_spec {n : Nat} {xs : List Nat} (h : indices n xs = true) :
    (∀ i ∈ xs, i < n) ∧ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [indices, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hi, hne⟩, his⟩ := h
    obtain ⟨hb, hd⟩ := ih his
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hd⟩⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h'
      · exact hi
      · exact hb j h'
    · intro h'
      have := List.contains_iff_mem.mpr h'
      simp_all

private lemma indices_map {α : Type*} {f : Nat → α} {n : Nat} {xs : List Nat}
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (h : indices n xs = true) : (xs.map f).Nodup := by
  obtain ⟨hb, hd⟩ := indices_spec h
  exact hd.map_on fun i hi j hj => inj i j (hb i hi) (hb j hj)

private lemma lookup_spec {es : List Edge} {i j r : Nat} (h : lookup i j es = some r) :
    (i,j,r) ∈ es ∨ (j,i,r) ∈ es := by
  induction es with
  | nil => simp [lookup] at h
  | cons edge es ih =>
    rcases edge with ⟨a,b,t⟩
    rw [lookup] at h
    split at h
    · rename_i he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      have hr := Option.some.inj h
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hr]
    · exact (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

variable {V C : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {col : V → V → C} {b : Config} {s : State}
  {v : Nat → V} {c : Nat → C}

private lemma lookup_sound (H : Minimal G col) (R : Real G col b s v c)
    {i j r : Nat} (h : lookup i j s.es = some r) :
    G.Adj (v i) (v j) ∧ col (v i) (v j) = c r := by
  rcases lookup_spec h with h' | h'
  · exact (R.edges i j r h').2.2.2
  · obtain ⟨ha, he⟩ := (R.edges j i r h').2.2.2
    exact ⟨ha.symm, (H.symm _ _ ha.symm).trans he⟩

private lemma read_sound (H : Minimal G col) (R : Real G col b s v c)
    {i : Nat} {is rs : List Nat} (h : readLabels s.es i is = some rs) :
    (v i :: is.map v).IsChain G.Adj ∧
    List.zipWith col (v i :: is.map v) (is.map v) = rs.map c := by
  induction is generalizing i rs with
  | nil =>
    simp only [readLabels, Option.some.injEq] at h
    subst rs
    exact ⟨List.isChain_singleton _, rfl⟩
  | cons j js ih =>
    rw [readLabels] at h
    cases hh : lookup i j s.es with
    | none => simp [hh] at h
    | some r =>
      cases ht : readLabels s.es j js with
      | none => simp [hh, ht] at h
      | some ts =>
        simp only [hh, ht, Option.some.injEq] at h
        subst rs
        obtain ⟨ha, he⟩ := lookup_sound H R hh
        obtain ⟨hw, hc⟩ := ih ht
        exact ⟨List.isChain_cons_cons.mpr ⟨ha, hw⟩, congrArg₂ List.cons he hc⟩

/-- Soundness of the path witness checker for every realization. -/
theorem bad_sound {vs : List Nat} (H : Minimal G col) (R : Real G col b s v c)
    (h : bad b s vs = true) : False := by
  cases vs with
  | nil => simp [bad] at h
  | cons i is =>
    simp only [bad, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hsize, hv⟩, hc⟩ := h
    cases hr : readLabels s.es i is with
    | none => simp [hr] at hc
    | some rs =>
      simp only [hr] at hc
      obtain ⟨hw, he⟩ := read_sound H R hr
      apply R.ban ((i :: is).map v)
      · rcases hsize with h₇ | ⟨h₀, hlen⟩
        · left; simp [h₇]
        · right; simp [h₀, hlen]
      · refine ⟨indices_map R.injV hv, hw, ?_⟩
        change (List.zipWith col (v i :: is.map v) (is.map v)).Nodup
        rw [he]
        exact indices_map R.injC hc

#print axioms bad_sound

end Rainbow6.Charge.Cert
