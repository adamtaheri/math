import AllN.OwnA
import HighConn.Basic

/-! # The tree of a colouring and the exchange lemma -/

open Finset Packing HighConn

namespace AllN

variable {V : Type*} [Fintype V] [DecidableEq V] {c P l : ℕ} {χ : Sym2 V → Fin l} {j : ℕ}

open Tr

/-! ### the first small separation -/

/-- number of pairs of sets -/
noncomputable def NS (V : Type*) [Fintype V] [DecidableEq V] : ℕ := Fintype.card (Finset V × Finset V)

/-- a fixed enumeration of the pairs of sets -/
noncomputable def dec (n : ℕ) : Finset V × Finset V :=
  if h : n < Fintype.card (Finset V × Finset V) then (Fintype.equivFin (Finset V × Finset V)).symm ⟨n, h⟩ else (∅, ∅)

theorem bld_dec (S T : Finset V) : ∃ n < NS V, dec n = (S, T) := by
  refine ⟨Fintype.equivFin (Finset V × Finset V) (S, T), Fin.is_lt _, ?_⟩
  unfold dec
  rw [dite_eq_left (Fin.is_lt _)]
  simp

open Classical in
/-- index of the first small separation -/
noncomputable def sidx (c : ℕ) (H : SimpleGraph V) (X : Finset V) : ℕ :=
  if h : ∃ n, n < NS V ∧ IsSep c H X (dec n).1 (dec n).2 then Nat.find h else NS V

theorem bld_sidx_le (H : SimpleGraph V) (X : Finset V) : sidx c H X ≤ NS V := by
  classical
  unfold sidx; split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

theorem bld_sidx_sep {H : SimpleGraph V} {X : Finset V} (h : sidx c H X < NS V) :
    IsSep c H X (dec (V := V) (sidx c H X)).1 (dec (V := V) (sidx c H X)).2 := by
  classical
  unfold sidx at h ⊢; split_ifs at h ⊢ with h1
  · exact (Nat.find_spec h1).2
  · exact absurd h (lt_irrefl _)

theorem bld_sidx_min {H : SimpleGraph V} {X : Finset V} {n : ℕ} (hn : n < NS V) (h : IsSep c H X (dec (V := V) n).1 (dec (V := V) n).2) :
    sidx c H X ≤ n := by
  classical
  unfold sidx
  rw [dite_eq_left ⟨n, hn, h⟩]
  exact Nat.find_min' _ ⟨hn, h⟩

theorem bld_sidx_mono {H H' : SimpleGraph V} {X : Finset V} (h : ∀ S T, IsSep c H' X S T → IsSep c H X S T) :
    sidx c H X ≤ sidx c H' X := by
  by_cases h1 : sidx c H' X < NS V
  · exact bld_sidx_min h1 (h _ _ (bld_sidx_sep h1))
  · have := bld_sidx_le (c := c) H X; omega

theorem bld_cc {H : SimpleGraph V} {X : Finset V} (hX : c + 1 ≤ X.card) (h : ¬ sidx c H X < NS V) : CC c H X := by
  refine ⟨hX, fun A B hA hB hd hs hno => ?_⟩
  by_contra hlt
  push Not at hlt
  set W := X \ (A ∪ B) with hW
  obtain ⟨n, hn, he⟩ := bld_dec (A ∪ W) (B ∪ W)
  have dAB : ∀ x, x ∈ A → x ∈ B → False := fun x h h' => disjoint_left.1 hd h h'
  have e1 : (A ∪ W) \ (B ∪ W) = A := by
    ext x
    simp only [hW, mem_sdiff, mem_union]
    have := dAB x
    tauto
  have e2 : (B ∪ W) \ (A ∪ W) = B := by
    ext x
    simp only [hW, mem_sdiff, mem_union]
    have := dAB x
    tauto
  refine h (lt_of_le_of_lt (bld_sidx_min hn ?_) hn)
  rw [he]
  refine ⟨?_, by rw [e1]; exact hA, by rw [e2]; exact hB, ?_, by rw [e1, e2]; exact hno⟩
  · ext x
    have := @hs x
    simp only [hW, mem_sdiff, mem_union] at this ⊢
    tauto
  · refine lt_of_le_of_lt (card_le_card fun x hx => ?_) hlt
    have := dAB x
    simp only [mem_inter, mem_union] at hx
    tauto

/-! ### values -/

open Classical in
/-- the value of a node, from the indices `s` of the first separations of the classes -/
noncomputable def vl (M l : ℕ) (s : ℕ → ℕ) (par : ℕ) : ℕ ×ₗ ℕ :=
  if par < l ∧ s par < M then toLex (0, s par)
  else if h : ∃ i, i < l ∧ s i < M then toLex (1 + Nat.find h, s (Nat.find h)) else toLex (1 + l, 0)

/-- the splitter -/
def spl (v : ℕ ×ₗ ℕ) (par : ℕ) : ℕ := if (ofLex v).1 = 0 then par else (ofLex v).1 - 1

theorem bld_spl (i a par : ℕ) : spl (toLex (1 + i, a)) par = i := by
  unfold spl
  exact (ite_eq_right (show ¬ (1 + i = 0) by omega)).trans (by show 1 + i - 1 = i; omega)

theorem bld_vl (M l : ℕ) (s : ℕ → ℕ) (par : ℕ) :
    (vl M l s par = toLex (0, s par) ∧ par < l ∧ s par < M) ∨
    (∃ i, vl M l s par = toLex (1 + i, s i) ∧ i < l ∧ s i < M ∧ (∀ k < i, ¬ s k < M) ∧ ¬ (par < l ∧ s par < M)) ∨
    (vl M l s par = toLex (1 + l, 0) ∧ (∀ k < l, ¬ s k < M)) := by
  classical
  unfold vl
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · refine Or.inr (Or.inl ⟨Nat.find h2, rfl, (Nat.find_spec h2).1, (Nat.find_spec h2).2, fun k hk hs => ?_, h1⟩)
    exact Nat.find_min h2 hk ⟨hk.trans (Nat.find_spec h2).1, hs⟩
  · exact Or.inr (Or.inr ⟨rfl, fun k hk hs => h2 ⟨k, hk, hs⟩⟩)

theorem bld_lex {a b a' b' : ℕ} : (toLex (a, b) : ℕ ×ₗ ℕ) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  rw [Prod.Lex.toLex_lt_toLex]

theorem bld_lex_le {a b a' b' : ℕ} : (toLex (a, b) : ℕ ×ₗ ℕ) ≤ toLex (a', b') ↔ a < a' ∨ a = a' ∧ b ≤ b' := by
  rw [Prod.Lex.toLex_le_toLex]

/-- class `j` is looked at -/
def Lk (j : ℕ) (v : ℕ ×ₗ ℕ) (par : ℕ) : Prop := j = par ∨ 1 + j ≤ (ofLex v).1

theorem bld_vl_le {M l : ℕ} {s s' : ℕ → ℕ} {par : ℕ} (hM : ∀ k, s' k ≤ M)
    (h : ∀ k < l, Lk k (vl M l s par) par → s k ≤ s' k) :
    vl M l s par ≤ vl M l s' par ∧ ((ofLex (vl M l s par)).1 ≠ 1 + l →
      s (spl (vl M l s par) par) < s' (spl (vl M l s par) par) → vl M l s par < vl M l s' par) := by
  rcases bld_vl M l s par with ⟨e, h1, h2⟩ | ⟨i, e, h1, h2, h3, h4⟩ | ⟨e, h1⟩
  · rw [e] at h ⊢
    have h3 := h par h1 (Or.inl rfl)
    have e0 : spl (toLex (0, s par)) par = par := by simp [spl]
    rw [e0]
    rcases bld_vl M l s' par with ⟨e', h1', h2'⟩ | ⟨i', e', h1', h2', h3', h4'⟩ | ⟨e', h1'⟩ <;> rw [e', bld_lex_le, bld_lex]
    · exact ⟨Or.inr ⟨rfl, h3⟩, fun _ h => Or.inr ⟨rfl, h⟩⟩
    · exact ⟨Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
    · exact ⟨Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
  · rw [e] at h ⊢
    have h5 : ∀ k ≤ i, s k ≤ s' k := fun k hk => h k (by omega) (Or.inr (by show 1 + k ≤ 1 + i; omega))
    have h6 : par < l → s par ≤ s' par := fun hp => h par hp (Or.inl rfl)
    have e0 : spl (toLex (1 + i, s i)) par = i := bld_spl _ _ _
    rw [e0]
    rcases bld_vl M l s' par with ⟨e', h1', h2'⟩ | ⟨i', e', h1', h2', h3', h4'⟩ | ⟨e', h1'⟩ <;> rw [e', bld_lex_le, bld_lex]
    · exfalso
      have := h6 h1'
      exact h4 ⟨h1', by omega⟩
    · have h7 := h5 i le_rfl
      rcases lt_trichotomy i i' with h8 | h8 | h8
      · exact ⟨Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
      · subst h8; exact ⟨Or.inr ⟨rfl, h7⟩, fun _ h => Or.inr ⟨rfl, h⟩⟩
      · exfalso
        have := h5 i' h8.le
        exact h3 i' h8 (by omega)
    · exact ⟨Or.inl (by omega), fun _ _ => Or.inl (by omega)⟩
  · have h2 : vl M l s' par = toLex (1 + l, 0) := by
      have h3 : ∀ k < l, ¬ s' k < M := fun k hk => by
        have := h k hk (Or.inr (by rw [e]; show 1 + k ≤ 1 + l; omega))
        have := h1 k hk
        omega
      rcases bld_vl M l s' par with ⟨e', h1', h2'⟩ | ⟨i', e', h1', h2', h3', h4'⟩ | ⟨e', h1'⟩
      · exact absurd h2' (h3 _ h1')
      · exact absurd h2' (h3 _ h1')
      · exact e'
    rw [e, h2]
    exact ⟨le_rfl, fun h => absurd rfl h⟩

/-- value of the node `(X,F)` with parent's splitter `par` -/
noncomputable def val (c : ℕ) (χ : Sym2 V → Fin l) (X : Finset V) (F : SimpleGraph V) (par : ℕ) : ℕ ×ₗ ℕ :=
  vl (NS V) l (fun k => sidx c (col F χ k) X) par

/-! ### the tree -/

/-- one step of the construction -/
noncomputable def mk (P l : ℕ) (rec : Finset V → SimpleGraph V → ℕ → Tr V) (X : Finset V) (F : SimpleGraph V) (par : ℕ) (v : ℕ ×ₗ ℕ) : Tr V :=
  if (ofLex v).1 = 1 + l then leaf ⟨X, F, par, spl v par, v⟩
  else if P < (dec (V := V) (ofLex v).2).1.card then
    if P < (dec (V := V) (ofLex v).2).2.card then
      two ⟨X, F, par, spl v par, v⟩ (dec (ofLex v).2).1 (dec (ofLex v).2).2
        (rec (dec (ofLex v).2).1 (sub P F (dec (ofLex v).2).1 (dec (ofLex v).2).2) (spl v par))
        (rec (dec (ofLex v).2).2 (sub P F (dec (ofLex v).2).2 (dec (ofLex v).2).1) (spl v par))
    else one ⟨X, F, par, spl v par, v⟩ (dec (ofLex v).2).1 (dec (ofLex v).2).2
        (rec (dec (ofLex v).2).1 (sub P F (dec (ofLex v).2).1 (dec (ofLex v).2).2) (spl v par))
  else if P < (dec (V := V) (ofLex v).2).2.card then
    one ⟨X, F, par, spl v par, v⟩ (dec (ofLex v).2).2 (dec (ofLex v).2).1
        (rec (dec (ofLex v).2).2 (sub P F (dec (ofLex v).2).2 (dec (ofLex v).2).1) (spl v par))
  else dead ⟨X, F, par, spl v par, v⟩

/-- the tree of a colouring -/
noncomputable def build (c P : ℕ) (χ : Sym2 V → Fin l) : ℕ → Finset V → SimpleGraph V → ℕ → Tr V
  | 0 => fun X F par => dead ⟨X, F, par, par, toLex (0, 0)⟩
  | n + 1 => fun X F par => mk P l (build c P χ n) X F par (val c χ X F par)

theorem bld_nd_mk (rec : Finset V → SimpleGraph V → ℕ → Tr V) (X : Finset V) (F : SimpleGraph V) (par : ℕ) (v : ℕ ×ₗ ℕ) :
    (mk P l rec X F par v).nd = ⟨X, F, par, spl v par, v⟩ := by
  unfold mk; split_ifs <;> rfl

theorem bld_key_mk (rec : Finset V → SimpleGraph V → ℕ → Tr V) (X : Finset V) (F : SimpleGraph V) (par : ℕ) (v : ℕ ×ₗ ℕ) :
    ∃ s, (mk P l rec X F par v).key = v :: s := by
  unfold mk; split_ifs <;> exact ⟨_, rfl⟩

theorem bld_nd (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ) :
    (build c P χ n X F par).nd.X = X ∧ (build c P χ n X F par).nd.F = F ∧ (build c P χ n X F par).nd.par = par := by
  cases n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n => unfold build; rw [bld_nd_mk]; exact ⟨rfl, rfl, rfl⟩

theorem bld_gd_mk {rec : Finset V → SimpleGraph V → ℕ → Tr V} {X : Finset V} {F : SimpleGraph V} {par : ℕ} {v : ℕ ×ₗ ℕ} :
    gd j (mk P l rec X F par v) ↔ (ofLex v).1 = 1 + l ∨ (spl v par ≠ par ∧ (j = par ∨ j < spl v par)) := by
  unfold mk; split_ifs with h1
  · exact ⟨fun _ => Or.inl h1, fun _ => trivial⟩
  all_goals exact ⟨fun h => Or.inr h, fun h => h.resolve_left h1⟩

/-- the tree depends only on the colours of the edges of `F` -/
theorem bld_congr {χ' : Sym2 V → Fin l} (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ)
    (h : ∀ u v, F.Adj u v → χ' s(u, v) = χ s(u, v)) : build c P χ' n X F par = build c P χ n X F par := by
  induction n generalizing X F par with
  | zero => rfl
  | succ n ih =>
    have h1 : val c χ' X F par = val c χ X F par := by
      unfold val
      have : ∀ k, col F χ' k = col F χ k := fun k => by
        ext u v
        show (F.Adj u v ∧ _) ↔ (F.Adj u v ∧ _)
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, by rw [← h u v a]; exact b⟩
        · rintro ⟨a, b⟩; exact ⟨a, by rw [h u v a]; exact b⟩
      simp only [this]
    have h2 : ∀ S T par, build c P χ' n S (sub P F S T) par = build c P χ n S (sub P F S T) par :=
      fun S T par => ih S _ par fun u v huv => h u v huv.1
    simp only [build, h1, mk, h2]

/-! ### comparison of keys -/

/-- the first difference is larger in the second list -/
def Better (a b : List (ℕ ×ₗ ℕ)) : Prop := ∃ p x y s s', a = p ++ x :: s ∧ b = p ++ y :: s' ∧ x < y

theorem bet_head {x y : ℕ ×ₗ ℕ} (h : x < y) (s s' : List (ℕ ×ₗ ℕ)) : Better (x :: s) (y :: s') := ⟨[], x, y, s, s', rfl, rfl, h⟩

theorem bet_cons (x : ℕ ×ₗ ℕ) {a b : List (ℕ ×ₗ ℕ)} (h : Better a b) : Better (x :: a) (x :: b) := by
  obtain ⟨p, y, z, s, s', rfl, rfl, h⟩ := h
  exact ⟨x :: p, y, z, s, s', rfl, rfl, h⟩

theorem bet_left {a b : List (ℕ ×ₗ ℕ)} (h : Better a b) (r r' : List (ℕ ×ₗ ℕ)) : Better (a ++ r) (b ++ r') := by
  obtain ⟨p, y, z, s, s', rfl, rfl, h⟩ := h
  exact ⟨p, y, z, s ++ r, s' ++ r', by simp, by simp, h⟩

theorem bet_right (r : List (ℕ ×ₗ ℕ)) {a b : List (ℕ ×ₗ ℕ)} (h : Better a b) : Better (r ++ a) (r ++ b) := by
  obtain ⟨p, y, z, s, s', rfl, rfl, h⟩ := h
  exact ⟨r ++ p, y, z, s, s', by simp, by simp, h⟩

theorem bet_lt {a b : List (ℕ ×ₗ ℕ)} (h : Better a b) : a < b := by
  obtain ⟨p, y, z, s, s', rfl, rfl, h⟩ := h
  induction p with
  | nil => exact List.Lex.rel h
  | cons x p ih => exact List.Lex.cons ih

/-- a colouring with a largest key -/
theorem bld_exists_best (hl : 0 < l) (c P n : ℕ) (X : Finset V) (G : SimpleGraph V) (par : ℕ) :
    ∃ χ : Sym2 V → Fin l, ∀ χ' : Sym2 V → Fin l, ¬ Better (build c P χ n X G par).key (build c P χ' n X G par).key := by
  classical
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  obtain ⟨χ, hχ⟩ := Finite.exists_max fun χ : Sym2 V → Fin l => (build c P χ n X G par).key
  exact ⟨χ, fun χ' h => absurd (bet_lt h) (not_lt.2 (hχ χ'))⟩

/-! ### moving one edge -/

/-- recolour the edge `uv` -/
def upd (χ : Sym2 V → Fin l) (u v : V) (i : Fin l) : Sym2 V → Fin l := fun z => if z = s(u, v) then i else χ z

/-- no small separation of the class of `uv` minus `uv` is crossed by `uv` -/
def CF (c : ℕ) (χ : Sym2 V → Fin l) (X : Finset V) (F : SimpleGraph V) (u v : V) : Prop :=
  ∀ S T, S ∪ T = X → (S ∩ T).card < c → u ∈ S \ T → v ∈ T \ S →
    ∃ a ∈ S \ T, ∃ b ∈ T \ S, (col F χ (χ s(u, v))).Adj a b ∧ ¬ (a = u ∧ b = v)

theorem bld_CF_mono {X Y : Finset V} {F F' : SimpleGraph V} {u v : V} (hYX : Y ⊆ X) (hF : F' ≤ F) (hu : u ∈ Y) (hv : v ∈ Y)
    (h : CF c χ Y F' u v) : CF c χ X F u v := by
  intro S T hU hcap hu' hv'
  rw [mem_sdiff] at hu' hv'
  obtain ⟨a, ha, b, hb, hab, hne⟩ := h (S ∩ Y) (T ∩ Y) (by rw [← union_inter_distrib_right, hU]; exact inter_eq_right.2 hYX)
    (lt_of_le_of_lt (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)) hcap)
    (mem_sdiff.2 ⟨mem_inter.2 ⟨hu'.1, hu⟩, fun h => hu'.2 (mem_inter.1 h).1⟩)
    (mem_sdiff.2 ⟨mem_inter.2 ⟨hv'.1, hv⟩, fun h => hv'.2 (mem_inter.1 h).1⟩)
  rw [mem_sdiff, mem_inter, mem_inter] at ha hb
  exact ⟨a, mem_sdiff.2 ⟨ha.1.1, fun h => ha.2 ⟨h, ha.1.2⟩⟩, b, mem_sdiff.2 ⟨hb.1.1, fun h => hb.2 ⟨h, hb.1.2⟩⟩,
    ⟨hF hab.1, hab.2⟩, hne⟩

theorem bld_upd_self (u v : V) (i : Fin l) : upd χ u v i s(u, v) = i := ite_eq_left rfl
theorem bld_upd_ne {u v : V} {i : Fin l} {z : Sym2 V} (h : z ≠ s(u, v)) : upd χ u v i z = χ z := ite_eq_right h

/-- the indices of the first separations do not go down -/
theorem bld_sidx_upd {X : Finset V} {F : SimpleGraph V} {u v : V} {i : Fin l} (hi : i ≠ χ s(u, v)) {k : ℕ}
    (h : k = χ s(u, v) → CF c χ X F u v) : sidx c (col F χ k) X ≤ sidx c (col F (upd χ u v i) k) X := by
  refine bld_sidx_mono fun S T hs => ?_
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun a ha b hb hab => ?_⟩
  by_cases he : s(a, b) = s(u, v)
  · have hk : k = χ s(u, v) := by rw [← he]; exact hab.2.symm
    have hno : ∀ a ∈ S \ T, ∀ b ∈ T \ S, (col F χ (χ s(u, v))).Adj a b → s(a, b) = s(u, v) := by
      intro a ha b hb hab
      by_contra hne
      refine hs.2.2.2.2 a ha b hb ⟨hab.1, ?_⟩
      rw [bld_upd_ne hne, hk]; exact hab.2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x, hx, y, hy, hxy, hne⟩ := h hk S T hs.1 hs.2.2.2.1 ha hb
      rcases Sym2.eq_iff.1 (hno x hx y hy hxy) with h1 | ⟨rfl, rfl⟩
      · exact hne h1
      · exact (mem_sdiff.1 ha).2 (mem_sdiff.1 hy).1
    · obtain ⟨x, hx, y, hy, hxy, hne⟩ := h hk T S (by rw [union_comm]; exact hs.1) (by rw [inter_comm]; exact hs.2.2.2.1) hb ha
      have h2 : (col F χ (χ s(b, a))).Adj y x := hxy.symm
      rcases Sym2.eq_iff.1 (hno y hy x hx h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_sdiff.1 ha).2 (mem_sdiff.1 hx).1
      · exact hne ⟨rfl, rfl⟩
  · exact hs.2.2.2.2 a ha b hb ⟨hab.1, by rw [bld_upd_ne he]; exact hab.2⟩

/-- facts about the chosen separation -/
theorem bld_val_sep {X : Finset V} {F : SimpleGraph V} {par : ℕ} (h : (ofLex (val c χ X F par)).1 ≠ 1 + l) :
    spl (val c χ X F par) par < l ∧ (ofLex (val c χ X F par)).2 = sidx c (col F χ (spl (val c χ X F par) par)) X ∧
    IsSep c (col F χ (spl (val c χ X F par) par)) X (dec (V := V) (ofLex (val c χ X F par)).2).1
      (dec (V := V) (ofLex (val c χ X F par)).2).2 := by
  have key : spl (val c χ X F par) par < l ∧ (ofLex (val c χ X F par)).2 = sidx c (col F χ (spl (val c χ X F par) par)) X ∧
      (ofLex (val c χ X F par)).2 < NS V := by
    rcases bld_vl (NS V) l (fun k => sidx c (col F χ k) X) par with ⟨e, h1, h2⟩ | ⟨i, e, h1, h2, -⟩ | ⟨e, -⟩
    · have e : val c χ X F par = _ := e
      have e0 : spl (val c χ X F par) par = par := by rw [e]; simp [spl]
      rw [e0, e]; exact ⟨h1, rfl, h2⟩
    · have e : val c χ X F par = _ := e
      have e0 : spl (val c χ X F par) par = i := by
        rw [e]; exact bld_spl _ _ _
      rw [e0, e]; exact ⟨h1, rfl, h2⟩
    · have e : val c χ X F par = _ := e
      exact absurd (by rw [e]; rfl) h
  refine ⟨key.1, key.2.1, ?_⟩
  have h1 := bld_sidx_sep (c := c) (H := col F χ (spl (val c χ X F par) par)) (X := X) (by rw [← key.2.1]; exact key.2.2)
  rw [← key.2.1] at h1
  exact h1

theorem bld_val_le {X : Finset V} {F : SimpleGraph V} {par : ℕ} {u v : V} {i : Fin l} (hi : i ≠ χ s(u, v))
    (h : Lk (χ s(u, v)) (val c χ X F par) par → CF c χ X F u v) : val c χ X F par ≤ val c (upd χ u v i) X F par :=
  (bld_vl_le (fun k => bld_sidx_le _ _) fun k _ hk => bld_sidx_upd hi fun hkj => h (hkj ▸ hk)).1

theorem bld_val_lt {X : Finset V} {F : SimpleGraph V} {par : ℕ} {u v : V} {i : Fin l} (hi : i ≠ χ s(u, v))
    (h : Lk (χ s(u, v)) (val c χ X F par) par → CF c χ X F u v) (hl : (ofLex (val c χ X F par)).1 ≠ 1 + l)
    (his : (i : ℕ) = spl (val c χ X F par) par) (huv : F.Adj u v)
    (hx : (u ∈ (dec (V := V) (ofLex (val c χ X F par)).2).1 \ (dec (V := V) (ofLex (val c χ X F par)).2).2 ∧
        v ∈ (dec (V := V) (ofLex (val c χ X F par)).2).2 \ (dec (V := V) (ofLex (val c χ X F par)).2).1) ∨
      (u ∈ (dec (V := V) (ofLex (val c χ X F par)).2).2 \ (dec (V := V) (ofLex (val c χ X F par)).2).1 ∧
        v ∈ (dec (V := V) (ofLex (val c χ X F par)).2).1 \ (dec (V := V) (ofLex (val c χ X F par)).2).2)) :
    val c χ X F par < val c (upd χ u v i) X F par := by
  refine (bld_vl_le (fun k => bld_sidx_le _ _) fun k _ hk => bld_sidx_upd hi fun hkj => h (hkj ▸ hk)).2 hl ?_
  obtain ⟨h1, h2, h3⟩ := bld_val_sep hl
  change sidx c (col F χ (spl (val c χ X F par) par)) X < sidx c (col F (upd χ u v i) (spl (val c χ X F par) par)) X
  refine lt_of_le_of_ne (bld_sidx_upd hi fun hkj => absurd (Fin.ext (his.trans hkj)) hi) fun he => ?_
  have h4 : sidx c (col F χ (spl (val c χ X F par) par)) X < NS V := by
    by_contra hn
    have : ∀ k, NS V ≤ k → dec (V := V) k = (∅, ∅) := fun k hk => dite_eq_right (not_lt.2 hk)
    rw [h2, this _ (not_lt.1 hn)] at h3
    simpa using h3.2.1
  have h5 := bld_sidx_sep (c := c) (H := col F (upd χ u v i) (spl (val c χ X F par) par)) (X := X) (by rw [← he]; exact h4)
  rw [← he, ← h2] at h5
  have hadj : (col F (upd χ u v i) (spl (val c χ X F par) par)).Adj u v := ⟨huv, by rw [bld_upd_self]; exact his⟩
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · exact h5.2.2.2.2 u a v b hadj
  · exact h5.2.2.2.2 v b u a hadj.symm

/-- `(Y,Z)` is the chosen separation, in one of the two orders -/
def Two (v : ℕ ×ₗ ℕ) (Y Z : Finset V) : Prop := (Y, Z) = dec (ofLex v).2 ∨ (Z, Y) = dec (ofLex v).2

/-- an improvement at a part is an improvement at the node -/
theorem bld_up {n : ℕ} {X : Finset V} {F : SimpleGraph V} {par : ℕ} {u v : V} {i : Fin l} (hi : i ≠ χ s(u, v))
    (h : Lk (χ s(u, v)) (val c χ X F par) par → CF c χ X F u v) (hl : (ofLex (val c χ X F par)).1 ≠ 1 + l)
    {Y Z : Finset V} (hYZ : Two (val c χ X F par) Y Z) (hY : P < Y.card) (huv : (sub P F Y Z).Adj u v)
    (hB : Better (build c P χ n Y (sub P F Y Z) (spl (val c χ X F par) par)).key
      (build c P (upd χ u v i) n Y (sub P F Y Z) (spl (val c χ X F par) par)).key) :
    Better (build c P χ (n + 1) X F par).key (build c P (upd χ u v i) (n + 1) X F par).key := by
  unfold build
  rcases (bld_val_le hi h).lt_or_eq with hlt | heq
  · obtain ⟨s, hs⟩ := bld_key_mk (P := P) (l := l) (build c P χ n) X F par (val c χ X F par)
    obtain ⟨s', hs'⟩ := bld_key_mk (P := P) (l := l) (build c P (upd χ u v i) n) X F par (val c (upd χ u v i) X F par)
    rw [hs, hs']; exact bet_head hlt _ _
  · rw [← heq]
    have hoth : P < Z.card → ∀ q, build c P (upd χ u v i) n Z (sub P F Z Y) q = build c P χ n Z (sub P F Z Y) q := by
      intro hZ q
      refine bld_congr n Z _ q fun a b hab => bld_upd_ne fun he => ?_
      have h1 := huv.2.2.2
      have h2 := hab.2
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 ⟨hZ, h2.1, h2.2.1⟩
      · exact h1 ⟨hZ, h2.2.1, h2.1⟩
    unfold mk
    rw [ite_eq_right hl, ite_eq_right hl]
    rcases hYZ with hYZ | hYZ
    · rw [← hYZ]
      dsimp only
      rw [ite_eq_left hY, ite_eq_left hY]
      by_cases hZ : P < Z.card
      · rw [ite_eq_left hZ, ite_eq_left hZ]
        exact bet_cons _ (bet_left hB _ _)
      · rw [ite_eq_right hZ, ite_eq_right hZ]
        exact bet_cons _ hB
    · rw [← hYZ]
      dsimp only
      by_cases hZ : P < Z.card
      · rw [ite_eq_left hZ, ite_eq_left hZ, ite_eq_left hY, ite_eq_left hY, hoth hZ]
        exact bet_cons _ (bet_right _ hB)
      · rw [ite_eq_right hZ, ite_eq_right hZ, ite_eq_left hY, ite_eq_left hY]
        exact bet_cons _ hB

theorem bld_xp_comm (F : SimpleGraph V) (S T : Finset V) : xp χ F j S T = xp χ F j T S := by
  ext e; rw [own_mem_xp, own_mem_xp]; tauto

/-- where a crossing pair of a zone comes from -/
theorem bld_cr_cases {n : ℕ} {X : Finset V} {F : SimpleGraph V} {par : ℕ} {e : V × V}
    (he : e ∈ cr χ j (build c P χ (n + 1) X F par)) : (ofLex (val c χ X F par)).1 ≠ 1 + l ∧
    (e ∈ xp χ F j (dec (V := V) (ofLex (val c χ X F par)).2).1 (dec (V := V) (ofLex (val c χ X F par)).2).2 ∨
      ∃ Y Z, Two (val c χ X F par) Y Z ∧ P < Y.card ∧
        e ∈ zc χ j (build c P χ n Y (sub P F Y Z) (spl (val c χ X F par) par))) := by
  unfold build mk at he
  split_ifs at he with h1 h2 h3 h4
  · exact absurd he (notMem_empty _)
  · refine ⟨h1, ?_⟩
    rw [own_cr_two, mem_union, mem_union] at he
    rcases he with he | he | he
    · exact Or.inl he
    · exact Or.inr ⟨_, _, Or.inl rfl, h2, he⟩
    · exact Or.inr ⟨_, _, Or.inr rfl, h3, he⟩
  · refine ⟨h1, ?_⟩
    rw [own_cr_one, mem_union] at he
    exact he.imp id fun he => ⟨_, _, Or.inl rfl, h2, he⟩
  · refine ⟨h1, ?_⟩
    rw [own_cr_one, mem_union] at he
    refine he.imp (fun h => ?_) fun he => ⟨_, _, Or.inr rfl, h4, he⟩
    rw [bld_xp_comm]; exact h
  · exact absurd he (notMem_empty _)

theorem bld_cr_cp {n : ℕ} {X : Finset V} {F : SimpleGraph V} {par : ℕ} {e : V × V}
    (he : e ∈ cr χ j (build c P χ n X F par)) : e ∈ cp χ F j := by
  induction n generalizing X F par with
  | zero => exact absurd he (notMem_empty _)
  | succ n ih =>
    rcases (bld_cr_cases he).2 with h | ⟨Y, Z, -, -, h⟩
    · exact (own_mem_xp.1 h).1
    · exact (own_sub_cp.1 (ih (own_zc_sub_cr _ h))).1

/-- a crossing edge of the zone of a node where its class is not good: moving it gives a better key -/
theorem bld_zone (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ) {u v : V} (hj : j < l)
    (he : (u, v) ∈ zc χ j (build c P χ n X F par)) :
    par ≠ j ∧ ∃ i : Fin l, i ≠ χ s(u, v) ∧ Better (build c P χ n X F par).key (build c P (upd χ u v i) n X F par).key := by
  induction n generalizing X F par with
  | zero => exact absurd (own_zc_sub_cr _ he) (notMem_empty _)
  | succ n ih =>
    have hng : ¬ gd j (build c P χ (n + 1) X F par) := fun hg => by
      unfold zc at he; rw [ite_eq_left hg] at he; exact notMem_empty _ he
    have hcr := own_zc_sub_cr _ he
    have hcp := own_mem_cp.1 (bld_cr_cp hcr)
    have hcol : (χ s(u, v) : ℕ) = j := hcp.2
    obtain ⟨hl, hcase⟩ := bld_cr_cases hcr
    obtain ⟨h1, h2, h3⟩ := bld_val_sep hl
    unfold build at hng
    rw [bld_gd_mk, not_or] at hng
    -- the class is not the splitter
    have hjs : spl (val c χ X F par) par ≠ j := by
      rintro hjs
      rcases hcase with h | ⟨Y, Z, -, -, h⟩
      · obtain ⟨a, b⟩ := own_mem_xp.1 h
        have a := own_mem_cp.1 a
        rw [hjs] at h3
        rcases b with ⟨b, d⟩ | ⟨b, d⟩
        · exact h3.2.2.2.2 u b v d a
        · exact h3.2.2.2.2 v d u b (show (col F χ j).Adj u v from a).symm
      · exact (ih _ _ _ h).1 hjs
    have hLk : ¬ Lk j (val c χ X F par) par := by
      intro hLk
      have hng := hng.2
      unfold spl at hjs hng
      unfold Lk at hLk
      split_ifs at hjs hng with h0
      · omega
      · rcases bld_vl (NS V) l (fun k => sidx c (col F χ k) X) par with ⟨e, k1, k2⟩ | ⟨i, e, k1, k2, k3, k4⟩ | ⟨e, -⟩
        · exact h0 (by unfold val; rw [e]; rfl)
        · have e1 : (ofLex (val c χ X F par)).1 = 1 + i := by unfold val; rw [e]; rfl
          rw [e1] at hjs hng hLk
          by_cases hip : i = par
          · subst hip; exact k4 ⟨k1, k2⟩
          · omega
        · exact hl (by unfold val; rw [e]; rfl)
    refine ⟨fun hp => hLk (Or.inl hp.symm), ?_⟩
    have hLk' : Lk (χ s(u, v)) (val c χ X F par) par → CF c χ X F u v := fun h => absurd (hcol ▸ h) hLk
    rcases hcase with h | ⟨Y, Z, hYZ, hY, h⟩
    · have hi : (⟨spl (val c χ X F par) par, h1⟩ : Fin l) ≠ χ s(u, v) := fun h => hjs (by rw [← hcol, ← h])
      refine ⟨⟨spl (val c χ X F par) par, h1⟩, hi, ?_⟩
      have hlt := bld_val_lt hi hLk' hl rfl hcp.1 (own_mem_xp.1 h).2
      unfold build
      obtain ⟨s, hs⟩ := bld_key_mk (P := P) (l := l) (build c P χ n) X F par (val c χ X F par)
      obtain ⟨s', hs'⟩ := bld_key_mk (P := P) (l := l) (build c P (upd χ u v ⟨spl (val c χ X F par) par, h1⟩) n) X F par
        (val c (upd χ u v ⟨spl (val c χ X F par) par, h1⟩) X F par)
      rw [hs, hs']; exact bet_head hlt _ _
    · obtain ⟨-, i, hi, hB⟩ := ih _ _ _ h
      exact ⟨i, hi, bld_up hi hLk' hl hYZ hY (own_mem_cp.1 (bld_cr_cp (own_zc_sub_cr _ h))).1 hB⟩

/-- the same at a node where the class is good, if the edge is not critical -/
theorem bld_good (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ) {u v : V} (hj : j < l)
    (hg : gd j (build c P χ n X F par)) (he : (u, v) ∈ cr χ j (build c P χ n X F par)) (hCF : CF c χ X F u v) :
    ∃ i : Fin l, i ≠ χ s(u, v) ∧ Better (build c P χ n X F par).key (build c P (upd χ u v i) n X F par).key := by
  cases n with
  | zero => exact absurd he (notMem_empty _)
  | succ n =>
    have hcp := own_mem_cp.1 (bld_cr_cp he)
    have hcol : (χ s(u, v) : ℕ) = j := hcp.2
    obtain ⟨hl, hcase⟩ := bld_cr_cases he
    obtain ⟨h1, h2, h3⟩ := bld_val_sep hl
    rcases hcase with h | ⟨Y, Z, hYZ, hY, h⟩
    · have hjs : spl (val c χ X F par) par ≠ j := by
        rintro hjs
        obtain ⟨a, b⟩ := own_mem_xp.1 h
        have a := own_mem_cp.1 a
        rw [hjs] at h3
        rcases b with ⟨b, d⟩ | ⟨b, d⟩
        · exact h3.2.2.2.2 u b v d a
        · exact h3.2.2.2.2 v d u b (show (col F χ j).Adj u v from a).symm
      have hi : (⟨spl (val c χ X F par) par, h1⟩ : Fin l) ≠ χ s(u, v) := fun h => hjs (by rw [← hcol, ← h])
      refine ⟨⟨spl (val c χ X F par) par, h1⟩, hi, ?_⟩
      have hlt := bld_val_lt hi (fun _ => hCF) hl rfl hcp.1 (own_mem_xp.1 h).2
      unfold build
      obtain ⟨s, hs⟩ := bld_key_mk (P := P) (l := l) (build c P χ n) X F par (val c χ X F par)
      obtain ⟨s', hs'⟩ := bld_key_mk (P := P) (l := l) (build c P (upd χ u v ⟨spl (val c χ X F par) par, h1⟩) n) X F par
        (val c (upd χ u v ⟨spl (val c χ X F par) par, h1⟩) X F par)
      rw [hs, hs']; exact bet_head hlt _ _
    · obtain ⟨-, i, hi, hB⟩ := bld_zone n _ _ _ hj h
      exact ⟨i, hi, bld_up hi (fun _ => hCF) hl hYZ hY (own_mem_cp.1 (bld_cr_cp (own_zc_sub_cr _ h))).1 hB⟩

/-- no recolouring of an uncritical edge improves the key of the subtree -/
def LO (c P : ℕ) (χ : Sym2 V → Fin l) (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ) : Prop :=
  ∀ u v, F.Adj u v → CF c χ X F u v → ∀ i : Fin l, i ≠ χ s(u, v) →
    ¬ Better (build c P χ n X F par).key (build c P (upd χ u v i) n X F par).key

theorem bld_LO_kid {n : ℕ} {X : Finset V} {F : SimpleGraph V} {par : ℕ} (h : LO c P χ (n + 1) X F par)
    (hl : (ofLex (val c χ X F par)).1 ≠ 1 + l) {Y Z : Finset V} (hYZ : Two (val c χ X F par) Y Z) (hY : P < Y.card) :
    LO c P χ n Y (sub P F Y Z) (spl (val c χ X F par) par) := by
  intro u v huv hCF i hi hB
  obtain ⟨-, -, h3⟩ := bld_val_sep hl
  have hYX : Y ⊆ X := by
    rcases hYZ with hYZ | hYZ <;> rw [← hYZ] at h3
    · rw [← h3.1]; exact subset_union_left
    · rw [← h3.1]; exact subset_union_right
  have hCF' : CF c χ X F u v := bld_CF_mono hYX (fun a b (hab : (sub P F Y Z).Adj a b) => hab.1) huv.2.1 huv.2.2.1 hCF
  exact h u v huv.1 hCF' i hi (bld_up hi (fun _ => hCF') hl hYZ hY huv hB)

theorem bld_ok_one {n : Nd V} {S T : Finset V} {t : Tr V} (h : Loc c P χ (one n S T t)) (h1 : Ok c P χ t) : Ok c P χ (one n S T t) := by
  intro A hA
  cases hA with
  | refl => exact h
  | one _ _ _ hA => exact h1 A hA

theorem bld_ok_two {n : Nd V} {S T : Finset V} {t r : Tr V} (h : Loc c P χ (two n S T t r)) (h1 : Ok c P χ t) (h2 : Ok c P χ r) :
    Ok c P χ (two n S T t r) := by
  intro A hA
  cases hA with
  | refl => exact h
  | left _ _ _ _ hA => exact h1 A hA
  | right _ _ _ _ hA => exact h2 A hA

theorem bld_ok (hP : c ≤ P) (n : ℕ) (X : Finset V) (F : SimpleGraph V) (par : ℕ) (hn : X.card ≤ n) (hX : P < X.card)
    (hF : ∀ u v, F.Adj u v → u ∈ X ∧ v ∈ X) (hLO : LO c P χ n X F par) : Ok c P χ (build c P χ n X F par) := by
  induction n generalizing X F par with
  | zero => omega
  | succ n ih =>
    obtain ⟨n1, n2, n3⟩ := bld_nd (c := c) (P := P) (χ := χ) (n + 1) X F par
    -- the class is good where it should be
    have hcc : ∀ j < l, gd j (build c P χ (n + 1) X F par) → CC c (col F χ j) X := by
      intro j hj hg
      refine bld_cc (by omega) ?_
      unfold build at hg
      rw [bld_gd_mk] at hg
      rcases bld_vl (NS V) l (fun k => sidx c (col F χ k) X) par with ⟨e, h1, h2⟩ | ⟨i, e, h1, h2, h3, h4⟩ | ⟨e, h1⟩
      · have e1 : (ofLex (val c χ X F par)).1 = 0 := by unfold val; rw [e]; rfl
        have e0 : spl (val c χ X F par) par = par := by unfold spl; rw [ite_eq_left e1]
        rw [e0, e1] at hg; omega
      · have e1 : (ofLex (val c χ X F par)).1 = 1 + i := by unfold val; rw [e]; rfl
        have e0 : spl (val c χ X F par) par = i := by unfold spl; rw [ite_eq_right (by omega), e1]; omega
        rw [e0, e1] at hg
        rcases hg with hg | ⟨-, hg | hg⟩
        · omega
        · subst hg; exact fun h => h4 ⟨hj, h⟩
        · exact h3 j hg
      · exact h1 j hj
    have hcrit : ∀ j < l, gd j (build c P χ (n + 1) X F par) → ∀ u v, (u, v) ∈ cr χ j (build c P χ (n + 1) X F par) →
        ∃ S T, S ∪ T = X ∧ (S ∩ T).card < c ∧ u ∈ S \ T ∧ v ∈ T \ S ∧
          ∀ a ∈ S \ T, ∀ b ∈ T \ S, (col F χ j).Adj a b → a = u ∧ b = v := by
      intro j hj hg u v he
      by_contra hcon
      push Not at hcon
      have hcp := own_mem_cp.1 (bld_cr_cp he)
      have hCF : CF c χ X F u v := by
        intro S T hU hcap hu hv
        obtain ⟨a, ha, b, hb, hab, hne⟩ := hcon S T hU hcap hu hv
        refine ⟨a, ha, b, hb, ?_, fun h => hne h.1 h.2⟩
        have : (χ s(u, v) : ℕ) = j := hcp.2
        rw [this]; exact hab
      obtain ⟨i, hi, hB⟩ := bld_good (n + 1) X F par hj hg he hCF
      exact hLO u v hcp.1 hCF i hi hB
    have hloc : shape c P (build c P χ (n + 1) X F par) → Loc c P χ (build c P χ (n + 1) X F par) := by
      intro hs
      refine ⟨by rw [n1]; exact hX, by rw [n1, n2]; exact hF, by rw [n1, n2]; exact hcc, hs, by rw [n1, n2]; exact hcrit⟩
    -- the parts
    have hkid : (ofLex (val c χ X F par)).1 ≠ 1 + l → ∀ Y Z, Two (val c χ X F par) Y Z → P < Y.card →
        Ok c P χ (build c P χ n Y (sub P F Y Z) (spl (val c χ X F par) par)) := by
      intro hl Y Z hYZ hY
      obtain ⟨-, -, h3⟩ := bld_val_sep hl
      have hYX : Y.card < X.card := by
        rcases hYZ with hYZ | hYZ <;> rw [← hYZ] at h3 <;> refine card_lt_card ?_ <;> rw [← h3.1]
        · obtain ⟨y, hy⟩ := h3.2.2.1
          rw [mem_sdiff] at hy
          exact ⟨subset_union_left, fun h => hy.2 (h (mem_union_right _ hy.1))⟩
        · obtain ⟨y, hy⟩ := h3.2.1
          rw [mem_sdiff] at hy
          exact ⟨subset_union_right, fun h => hy.2 (h (mem_union_left _ hy.1))⟩
      exact ih Y _ _ (by omega) hY (fun u v huv => ⟨huv.2.1, huv.2.2.1⟩) (bld_LO_kid hLO hl hYZ hY)
    unfold build mk at hloc ⊢
    split_ifs at hloc ⊢ with h1 h2 h3 h4
    · intro A hA
      cases hA with
      | refl => exact hloc trivial
    · obtain ⟨-, -, h5⟩ := bld_val_sep h1
      refine bld_ok_two (hloc ⟨⟨h5.1, h5.2.2.2.1, h5.2.1, h5.2.2.1, h2⟩, h3, (bld_nd _ _ _ _).1, (bld_nd _ _ _ _).2.1,
        (bld_nd _ _ _ _).1, (bld_nd _ _ _ _).2.1⟩) (hkid h1 _ _ (Or.inl rfl) h2) (hkid h1 _ _ (Or.inr rfl) h3)
    · obtain ⟨-, -, h5⟩ := bld_val_sep h1
      exact bld_ok_one (hloc ⟨⟨h5.1, h5.2.2.2.1, h5.2.1, h5.2.2.1, h2⟩, not_lt.1 h3, (bld_nd _ _ _ _).1, (bld_nd _ _ _ _).2.1⟩)
        (hkid h1 _ _ (Or.inl rfl) h2)
    · obtain ⟨-, -, h5⟩ := bld_val_sep h1
      exact bld_ok_one (hloc ⟨⟨by rw [union_comm]; exact h5.1, by rw [inter_comm]; exact h5.2.2.2.1, h5.2.2.1, h5.2.1, h4⟩,
        not_lt.1 h2, (bld_nd _ _ _ _).1, (bld_nd _ _ _ _).2.1⟩) (hkid h1 _ _ (Or.inr rfl) h4)
    · intro A hA
      cases hA with
      | refl =>
        refine hloc ?_
        obtain ⟨-, -, h5⟩ := bld_val_sep h1
        show X.card ≤ 2 * P
        rw [← h5.1]
        have := card_union_le (dec (V := V) (ofLex (val c χ X F par)).2).1 (dec (V := V) (ofLex (val c χ X F par)).2).2
        omega

/-- **The tree of a best colouring.** -/
theorem exists_tree (hl : 0 < l) (hP : c ≤ P) (hV : P < Fintype.card V) (G : SimpleGraph V) :
    ∃ (χ : Sym2 V → Fin l) (R : Tr V), Ok c P χ R ∧ R.nd.X = univ ∧ R.nd.F = G ∧ ∀ j < l, zc χ j R = ∅ := by
  obtain ⟨χ, hχ⟩ := bld_exists_best (V := V) hl c P (Fintype.card V) univ G l
  refine ⟨χ, build c P χ (Fintype.card V) univ G l, ?_, (bld_nd _ _ _ _).1, (bld_nd _ _ _ _).2.1, fun j hj => ?_⟩
  · refine bld_ok hP _ _ _ _ (by rw [card_univ]) (by rw [card_univ]; exact hV) (fun u v _ => ⟨mem_univ _, mem_univ _⟩) ?_
    exact fun u v _ _ i _ => hχ _
  · refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨-, i, -, hB⟩ := bld_zone (u := e.1) (v := e.2) _ _ _ _ hj he
    exact hχ _ hB

end AllN
