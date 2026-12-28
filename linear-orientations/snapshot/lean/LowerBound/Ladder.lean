import LowerBound.Blowup

/-! # The ladder of triangles

Vertices: two caps, and for every level `i < u` two triangles (rail `ρ : Bool`, corners `0, 1, 2`) and a middle vertex.
Edges: the triangle edges (once), the connector edges between corner `1` and the middle vertex (twice), and for `j ≤ u`, `ρ : Bool` the
link (twice) from corner `2` of level `j - 1` (the first cap if `j = 0`) to corner `0` of level `j` (the last cap if `j = u`).
For `u = 1` this is the 9-vertex graph: two triangles joined by three paths of length two. -/

open Finset

namespace LowerBound

/-- Vertices of the ladder. -/
abbrev LV (u : ℕ) := (Fin u × Bool × Fin 3) ⊕ (Fin u ⊕ Bool)

/-- Edges of the ladder. -/
abbrev LE' (u : ℕ) := (Fin u × Bool × Fin 3) ⊕ ((Fin u × Bool × Bool) ⊕ (Fin (u + 1) × Bool × Bool))

variable {u : ℕ}

abbrev tri (i : Fin u) (ρ : Bool) (v : Fin 3) : LV u := Sum.inl (i, ρ, v)
abbrev mid (i : Fin u) : LV u := Sum.inr (Sum.inl i)
abbrev cap (b : Bool) : LV u := Sum.inr (Sum.inr b)
/-- triangle edge `v` joins the corners `v` and `v + 1` -/
abbrev eT (i : Fin u) (ρ : Bool) (v : Fin 3) : LE' u := Sum.inl (i, ρ, v)
abbrev eC (i : Fin u) (ρ c : Bool) : LE' u := Sum.inr (Sum.inl (i, ρ, c))
abbrev eL (j : Fin (u + 1)) (ρ c : Bool) : LE' u := Sum.inr (Sum.inr (j, ρ, c))

/-- First end of an edge. -/
def src : LE' u → LV u
  | Sum.inl (i, ρ, v) => tri i ρ v
  | Sum.inr (Sum.inl (i, ρ, _)) => tri i ρ 1
  | Sum.inr (Sum.inr (j, ρ, _)) => if h : 0 < j.val then tri ⟨j.val - 1, by omega⟩ ρ 2 else cap false

/-- Second end of an edge. -/
def tgt : LE' u → LV u
  | Sum.inl (i, ρ, v) => tri i ρ (v + 1)
  | Sum.inr (Sum.inl (i, _, _)) => mid i
  | Sum.inr (Sum.inr (j, ρ, _)) => if h : j.val < u then tri ⟨j.val, h⟩ ρ 0 else cap true

/-- Cost of an edge. -/
def wt : LE' u → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

theorem sum_wt : ∑ e : LE' u, wt e = 20 * u + 4 := by
  simp [Fintype.sum_sum_type, wt]
  ring

theorem card_LE : Fintype.card (LE' u) = 14 * u + 4 := by simp; ring

theorem card_LV : Fintype.card (LV u) = 7 * u + 2 := by simp; ring

/-! ### Every cut has at least four edges -/

/-- Number of cut edges. -/
def ne (a b : Bool) : ℕ := if a ≠ b then 1 else 0

/-- Cut edges in one level, incoming links included: `x y` are the states of the vertices before the links. -/
def lev (x y a0 a1 a2 b0 b1 b2 c : Bool) : ℕ :=
  (ne x a0 + ne x a0 + (ne y b0 + ne y b0)) + (ne a0 a1 + ne a1 a2 + ne a2 a0 + (ne b0 b1 + ne b1 b2 + ne b2 b0)) +
    (ne a1 c + ne a1 c + (ne b1 c + ne b1 c))

theorem lev_mixed : ∀ x y a0 a1 a2 b0 b1 b2 c : Bool, x ≠ y → 2 ≤ lev x y a0 a1 a2 b0 b1 b2 c ∨ a2 ≠ b2 := by decide

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem lev_pure : ∀ x a0 a1 a2 b0 b1 b2 c : Bool, 4 ≤ lev x x a0 a1 a2 b0 b1 b2 c ∨
    (a2 ≠ b2 ∧ 2 ≤ lev x x a0 a1 a2 b0 b1 b2 c) ∨
    (a0 = x ∧ a1 = x ∧ a2 = x ∧ b0 = x ∧ b1 = x ∧ b2 = x ∧ c = x) := by decide

/-- State of the last corner of the previous level. -/
def prev (L : Bool) (g : ℕ → Bool → Fin 3 → Bool) (i : ℕ) (ρ : Bool) : Bool := if 0 < i then g (i - 1) ρ 2 else L

def levAt (L : Bool) (g : ℕ → Bool → Fin 3 → Bool) (m : ℕ → Bool) (i : ℕ) : ℕ :=
  lev (prev L g i true) (prev L g i false) (g i true 0) (g i true 1) (g i true 2) (g i false 0) (g i false 1) (g i false 2) (m i)

theorem ladder_inv (L : Bool) (g : ℕ → Bool → Fin 3 → Bool) (m : ℕ → Bool) (n : ℕ) :
    4 ≤ ∑ i ∈ range n, levAt L g m i ∨
    (prev L g n true ≠ prev L g n false ∧ 2 ≤ ∑ i ∈ range n, levAt L g m i) ∨
    ((∀ ρ, prev L g n ρ = L) ∧ ∀ i < n, m i = L ∧ ∀ ρ v, g i ρ v = L) := by
  induction n with
  | zero => right; right; simp [prev]
  | succ n ih =>
    rw [sum_range_succ]
    have hp : ∀ ρ, prev L g (n + 1) ρ = g n ρ 2 := fun ρ => by simp [prev]
    rw [hp, hp]
    rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · rcases lev_mixed _ _ (g n true 0) (g n true 1) (g n true 2) (g n false 0) (g n false 1) (g n false 2) (m n) h1 with h | h
      · left; unfold levAt at *; omega
      · right; left; exact ⟨h, by omega⟩
    · have he : levAt L g m n = lev L L (g n true 0) (g n true 1) (g n true 2) (g n false 0) (g n false 1) (g n false 2) (m n) := by
        rw [levAt, h1, h1]
      rcases lev_pure L (g n true 0) (g n true 1) (g n true 2) (g n false 0) (g n false 1) (g n false 2) (m n) with
        h | ⟨h, h'⟩ | ⟨a0, a1, a2, b0, b1, b2, c⟩
      · left; omega
      · right; left; exact ⟨h, by omega⟩
      · right; right
        have hg : ∀ ρ v, g n ρ v = L := by
          intro ρ v
          fin_cases v <;> cases ρ <;> assumption
        refine ⟨fun ρ => by rw [hp]; exact hg ρ 2, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h2 i h
        · exact ⟨c, hg⟩

theorem ladder_cut (σ : LV u → Bool) (hσ : ∃ x y, σ x ≠ σ y) :
    4 ≤ (univ.filter fun e : LE' u => σ (src e) ≠ σ (tgt e)).card := by
  set L := σ (cap false) with hL
  set g : ℕ → Bool → Fin 3 → Bool := fun i ρ v => if h : i < u then σ (tri ⟨i, h⟩ ρ v) else L with hg
  set m : ℕ → Bool := fun i => if h : i < u then σ (mid ⟨i, h⟩) else L with hm
  have hsum : (univ.filter fun e : LE' u => σ (src e) ≠ σ (tgt e)).card = ∑ i ∈ range u, levAt L g m i +
      (2 * ne (prev L g u true) (σ (cap true)) + 2 * ne (prev L g u false) (σ (cap true))) := by
    have hprev : ∀ (j : Fin (u + 1)) ρ c, σ (src (eL j ρ c)) = prev L g j ρ := by
      intro j ρ c
      simp only [src, prev, hg]
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    rw [card_filter]
    change ∑ e : LE' u, ne (σ (src e)) (σ (tgt e)) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range, ← add_assoc, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, hprev]
      simp [levAt, lev, hg, hm, src, tgt]
      ring
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, hprev]
      simp [tgt]
      ring
  rw [hsum]
  rcases ladder_inv L g m u with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · have : 1 ≤ ne (prev L g u true) (σ (cap true)) + ne (prev L g u false) (σ (cap true)) := by
      revert h1
      generalize prev L g u true = a
      generalize prev L g u false = b
      generalize σ (cap true) = c
      revert a b c
      decide
    omega
  · rw [h1, h1]
    by_cases hc : L = σ (cap true)
    · exfalso
      have hall : ∀ x, σ x = L := by
        rintro (⟨i, ρ, v⟩ | i | b)
        · simpa [hg] using (h2 i i.2).2 ρ v
        · simpa [hm] using (h2 i i.2).1
        · cases b
          · rfl
          · exact hc.symm
      obtain ⟨x, y, hxy⟩ := hσ
      exact hxy ((hall x).trans (hall y).symm)
    · have : ne L (σ (cap true)) = 1 := by simp [ne, hc]
      omega

/-! ### A lower bound for the cost of a 2-edge-connected spanning part -/

section cost

/-- Everything before link `j`. -/
def Lf (j : ℕ) : LV u → Prop
  | Sum.inl (i, _, _) => i.val < j
  | Sum.inr (Sum.inl i) => i.val < j
  | Sum.inr (Sum.inr b) => b = false

variable (n : LE' u → ℕ) (hn : ∀ σ : LV u → Prop, (∃ x y, σ x ∧ ¬ σ y) → ∀ L : List (LE' u),
  (∀ e, ¬ (σ (src e) ↔ σ (tgt e)) → e ∈ L) → 2 ≤ (L.map n).sum)

/-- Connector. -/
def P (i : Fin u) (ρ : Bool) : ℕ := n (eC i ρ true) + n (eC i ρ false)
/-- Link. -/
def K (j : Fin (u + 1)) (ρ : Bool) : ℕ := n (eL j ρ true) + n (eL j ρ false)
/-- Triangle degree. -/
def d (i : Fin u) (ρ : Bool) (v : Fin 3) : ℕ := n (eT i ρ v) + n (eT i ρ (v + 2))

include hn

theorem c_mid (i : Fin u) : 2 ≤ P n i true + P n i false := by
  have := hn (fun x => x = mid i) ⟨mid i, cap true, by simp⟩ [eC i true true, eC i true false, eC i false true, eC i false false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j, ρ', c⟩)
    · simp [src, tgt]
    · cases ρ' <;> cases c <;> simp [src, tgt]
    · simp only [src, tgt]; split_ifs <;> simp)
  simp [P] at *; omega

theorem c_side (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 1 + P n i ρ := by
  have := hn (fun x => x = tri i ρ 1) ⟨tri i ρ 1, cap true, by simp⟩ [eT i ρ 1, eT i ρ 0, eC i ρ true, eC i ρ false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j, ρ', c⟩)
    · fin_cases v <;> simp [src, tgt]
    · cases c <;> simp [src, tgt]
    · simp only [src, tgt]; split_ifs <;> simp)
  simp [P, d] at *; omega

theorem c_side' (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 1 + P n i (!ρ) := by
  have := hn (fun x => x = tri i ρ 1 ∨ x = mid i) ⟨tri i ρ 1, cap true, by simp⟩
    [eT i ρ 1, eT i ρ 0, eC i (!ρ) true, eC i (!ρ) false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j, ρ', c⟩)
    · fin_cases v <;> simp [src, tgt]
    · cases c <;> cases ρ <;> cases ρ' <;> simp [src, tgt]
    · simp only [src, tgt]; split_ifs <;> simp)
  simp [P, d] at *; omega

theorem c_sides (i : Fin u) : 2 ≤ d n i true 1 + d n i false 1 := by
  have := hn (fun x => x = tri i true 1 ∨ x = tri i false 1 ∨ x = mid i) ⟨mid i, cap true, by simp⟩
    [eT i true 1, eT i true 0, eT i false 1, eT i false 0] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j, ρ', c⟩)
    · cases ρ' <;> fin_cases v <;> simp [src, tgt]
    · cases ρ' <;> simp +contextual [src, tgt]
    · simp only [src, tgt]; split_ifs <;> simp)
  simp [d] at *; omega

theorem c_link (j : Fin (u + 1)) : 2 ≤ K n j true + K n j false := by
  have := hn (Lf j) ⟨cap false, cap true, by simp [Lf]⟩ [eL j true true, eL j true false, eL j false true, eL j false false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · simp [src, tgt, Lf]
    · simp [src, tgt, Lf]
    · intro h
      have : j' = j := by
        apply Fin.ext
        simp only [src, tgt] at h
        split_ifs at h <;> simp [Lf] at h <;> omega
      subst this
      cases ρ' <;> cases c <;> simp)
  simp [K] at *; omega

theorem c_out (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 2 + K n i.succ ρ := by
  have := hn (fun x => x = tri i ρ 2) ⟨tri i ρ 2, cap true, by simp⟩
    [eT i ρ 2, eT i ρ 1, eL i.succ ρ true, eL i.succ ρ false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt]
    · simp [src, tgt]
    · simp only [src, tgt]
      split_ifs <;> simp [Fin.ext_iff] <;> grind)
  simp [K, d] at *; omega

theorem c_in (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 0 + K n i.castSucc ρ := by
  have := hn (fun x => x = tri i ρ 0) ⟨tri i ρ 0, cap true, by simp⟩
    [eT i ρ 0, eT i ρ 2, eL i.castSucc ρ true, eL i.castSucc ρ false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt]
    · simp [src, tgt]
    · simp only [src, tgt]
      split_ifs <;> simp [Fin.ext_iff] <;> grind)
  simp [K, d] at *; omega

theorem c_out' (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 2 + K n i.succ (!ρ) := by
  have := hn (fun x => Lf (i + 1) x ∧ x ≠ tri i ρ 2) ⟨cap false, cap true, by simp [Lf]⟩
    [eT i ρ 2, eT i ρ 1, eL i.succ (!ρ) true, eL i.succ (!ρ) false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt, Lf]
    · simp [src, tgt, Lf]
    · have := i.2
      have := j'.2
      simp only [src, tgt]
      split_ifs <;> cases c <;> cases ρ <;> cases ρ' <;> simp [Fin.ext_iff, Lf] <;> omega)
  simp [K, d] at *; omega

theorem c_in' (i : Fin u) (ρ : Bool) : 2 ≤ d n i ρ 0 + K n i.castSucc (!ρ) := by
  have := hn (fun x => Lf i x ∨ x = tri i ρ 0) ⟨cap false, cap true, by simp [Lf]⟩
    [eT i ρ 0, eT i ρ 2, eL i.castSucc (!ρ) true, eL i.castSucc (!ρ) false] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt, Lf] <;> grind
    · simp [src, tgt, Lf]
    · have := i.2
      have := j'.2
      simp only [src, tgt]
      split_ifs <;> cases c <;> cases ρ <;> cases ρ' <;> simp [Fin.ext_iff, Lf] <;> omega)
  simp [K, d] at *; omega

theorem c_outs (i : Fin u) : 2 ≤ d n i true 2 + d n i false 2 := by
  have := hn (fun x => Lf (i + 1) x ∧ x ≠ tri i true 2 ∧ x ≠ tri i false 2) ⟨cap false, cap true, by simp [Lf]⟩
    [eT i true 2, eT i true 1, eT i false 2, eT i false 1] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> cases ρ' <;> simp [src, tgt, Lf]
    · simp [src, tgt, Lf]
    · have := i.2
      have := j'.2
      simp only [src, tgt]
      split_ifs <;> cases ρ' <;> simp [Fin.ext_iff, Lf] <;> omega)
  simp [d] at *; omega

theorem c_ins (i : Fin u) : 2 ≤ d n i true 0 + d n i false 0 := by
  have := hn (fun x => Lf i x ∨ x = tri i true 0 ∨ x = tri i false 0) ⟨cap false, cap true, by simp [Lf]⟩
    [eT i true 0, eT i true 2, eT i false 0, eT i false 2] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> cases ρ' <;> simp [src, tgt, Lf] <;> grind
    · simp [src, tgt, Lf]
    · have := i.2
      have := j'.2
      simp only [src, tgt]
      split_ifs <;> cases ρ' <;> simp [Fin.ext_iff, Lf] <;> omega)
  simp [d] at *; omega

theorem c_oi (i i' : Fin u) (hi : i'.val = i.val + 1) (ρ : Bool) : 2 ≤ d n i ρ 2 + d n i' ρ 0 := by
  have := hn (fun x => x = tri i ρ 2 ∨ x = tri i' ρ 0) ⟨tri i ρ 2, cap true, by simp⟩
    [eT i ρ 2, eT i ρ 1, eT i' ρ 0, eT i' ρ 2] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt]
      grind
    · simp [src, tgt]
    · simp only [src, tgt]
      split_ifs <;> simp [Fin.ext_iff] <;> grind)
  simp [d] at *; omega

theorem c_oi' (i i' : Fin u) (hi : i'.val = i.val + 1) (ρ : Bool) : 2 ≤ d n i ρ 2 + d n i' (!ρ) 0 := by
  have := hn (fun x => (Lf i' x ∧ x ≠ tri i ρ 2) ∨ x = tri i' (!ρ) 0) ⟨cap false, cap true, by simp [Lf]⟩
    [eT i ρ 2, eT i ρ 1, eT i' (!ρ) 0, eT i' (!ρ) 2] (by
    rintro (⟨i', ρ', v⟩ | ⟨i', ρ', c⟩ | ⟨j', ρ', c⟩)
    · fin_cases v <;> simp [src, tgt, Lf] <;> grind
    · simp [src, tgt, Lf]
    · simp only [src, tgt]
      split_ifs <;> cases ρ <;> cases ρ' <;> simp [Fin.ext_iff, Lf] <;> grind)
  simp [d] at *; omega

/-- `1` for an isolated corner. -/
def z (x : ℕ) : ℕ := if x = 0 then 1 else 0

omit hn in
/-- Triangle degree of the first end of link `j`; `2` for the cap. -/
def dO (j : Fin (u + 1)) (ρ : Bool) : ℕ := Fin.cases (motive := fun _ => ℕ) 2 (fun i => d n i ρ 2) j

omit hn in
/-- Triangle degree of the second end of link `j`; `2` for the cap. -/
def dI (j : Fin (u + 1)) (ρ : Bool) : ℕ := Fin.lastCases (motive := fun _ => ℕ) 2 (fun i => d n i ρ 0) j

theorem link_out (j : Fin (u + 1)) :
    (∀ ρ, 2 ≤ dO n j ρ + K n j ρ ∧ 2 ≤ dO n j ρ + K n j (!ρ)) ∧ 2 ≤ dO n j true + dO n j false := by
  induction j using Fin.cases with
  | zero => simp [dO]
  | succ i => simpa [dO] using
      ⟨⟨⟨c_out n hn i false, c_out' n hn i false⟩, ⟨c_out n hn i true, c_out' n hn i true⟩⟩, c_outs n hn i⟩

theorem link_in (j : Fin (u + 1)) :
    (∀ ρ, 2 ≤ dI n j ρ + K n j ρ ∧ 2 ≤ dI n j ρ + K n j (!ρ)) ∧ 2 ≤ dI n j true + dI n j false := by
  induction j using Fin.lastCases with
  | last => simp [dI]
  | cast i => simpa [dI] using
      ⟨⟨⟨c_in n hn i false, c_in' n hn i false⟩, ⟨c_in n hn i true, c_in' n hn i true⟩⟩, c_ins n hn i⟩

theorem link_io (j : Fin (u + 1)) (ρ : Bool) : 2 ≤ dO n j ρ + dI n j ρ ∧ 2 ≤ dO n j ρ + dI n j (!ρ) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp [dO]
  · rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨i', h⟩ | h
    · have hi : i'.val = i.val + 1 := by simpa using (congrArg Fin.val h).symm
      have h1 : ∀ σ, dI n i.succ σ = d n i' σ 0 := fun σ => by rw [h]; simp [dI]
      have h2 : ∀ σ, dO n i.succ σ = d n i σ 2 := fun σ => by simp [dO]
      rw [h1, h1, h2]
      exact ⟨c_oi n hn i i' hi ρ, c_oi' n hn i i' hi ρ⟩
    · have h1 : ∀ σ, dI n i.succ σ = 2 := fun σ => by rw [h]; simp [dI]
      rw [h1, h1]
      omega

/-- Cost of a pair of links. -/
theorem link_cost (j : Fin (u + 1)) : 2 + 2 * (z (dO n j true) + z (dO n j false) + z (dI n j true) + z (dI n j false)) ≤
    K n j true + K n j false := by
  obtain ⟨h1, h2⟩ := link_out n hn j
  obtain ⟨h3, h4⟩ := link_in n hn j
  have a1 := h1 true
  have a2 := h1 false
  have a3 := h3 true
  have a4 := h3 false
  have a5 := link_io n hn j true
  have a6 := link_io n hn j false
  have a7 := c_link n hn j
  simp only [Bool.not_true, Bool.not_false] at *
  unfold z
  split_ifs <;> omega

/-- Cost of a connector. -/
theorem conn_cost (i : Fin u) : 2 + 2 * (z (d n i true 1) + z (d n i false 1)) ≤ P n i true + P n i false := by
  have a1 := c_side n hn i true
  have a2 := c_side n hn i false
  have a3 := c_side' n hn i true
  have a4 := c_side' n hn i false
  have a5 := c_sides n hn i
  have a6 := c_mid n hn i
  simp only [Bool.not_true, Bool.not_false] at *
  unfold z
  split_ifs <;> omega

omit hn in
/-- Cost of a triangle. -/
theorem tri_cost (i : Fin u) (ρ : Bool) : 4 ≤ 2 * (n (eT i ρ 0) + n (eT i ρ 1) + n (eT i ρ 2)) +
    2 * (z (d n i ρ 0) + z (d n i ρ 1) + z (d n i ρ 2)) := by
  have e0 : d n i ρ 0 = n (eT i ρ 0) + n (eT i ρ 2) := rfl
  have e1 : d n i ρ 1 = n (eT i ρ 1) + n (eT i ρ 0) := rfl
  have e2 : d n i ρ 2 = n (eT i ρ 2) + n (eT i ρ 1) := rfl
  rw [e0, e1, e2]
  unfold z
  split_ifs <;> omega

/-- **Cost bound.** A 2-edge-connected spanning part of the ladder costs at least `12 u + 2`. -/
theorem cost_bound : 12 * u + 2 ≤ ∑ e, wt e * n e := by
  have h1 := sum_le_sum fun (i : Fin u) (_ : i ∈ univ) => tri_cost n i true
  have h2 := sum_le_sum fun (i : Fin u) (_ : i ∈ univ) => tri_cost n i false
  have h3 := sum_le_sum fun (i : Fin u) (_ : i ∈ univ) => conn_cost n hn i
  have h4 := sum_le_sum fun (j : Fin (u + 1)) (_ : j ∈ univ) => link_cost n hn j
  have hO : ∀ ρ, ∑ j, z (dO n j ρ) = ∑ i, z (d n i ρ 2) := fun ρ => by
    rw [Fin.sum_univ_succ]; simp [dO, show z 2 = 0 from rfl]
  have hI : ∀ ρ, ∑ j, z (dI n j ρ) = ∑ i, z (d n i ρ 0) := fun ρ => by
    rw [Fin.sum_univ_castSucc]; simp [dI, show z 2 = 0 from rfl]
  have hT : ∑ e, wt e * n e = 2 * (∑ i, (n (eT i true 0) + n (eT i true 1) + n (eT i true 2))) +
      2 * (∑ i, (n (eT i false 0) + n (eT i false 1) + n (eT i false 2))) + ∑ i, (P n i true + P n i false) +
      ∑ j, (K n j true + K n j false) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      mul_sum, mul_sum, ← sum_add_distrib, ← add_assoc]
    congr 1
    · congr 1
      · refine sum_congr rfl fun i _ => ?_
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, wt]
        ring
      · refine sum_congr rfl fun i _ => ?_
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, P]
        ring
    · refine sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, K]
      ring
  rw [hT]
  simp only [sum_add_distrib, ← mul_sum, hO, hI, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2 h3 h4 ⊢
  omega

end cost

end LowerBound
