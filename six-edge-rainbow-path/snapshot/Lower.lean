import Base

/-!
# The sharp lower construction for six-edge rainbow paths

The five-dimensional cube with antipodal edges is the six-color instance
of the Johnston–Rombach construction. The five coordinate directions and the
antipodal direction are distinct nonzero vectors whose sum is zero.
A rainbow six-step walk therefore returns to its initial vertex.

We take disjoint copies on blocks of 32 vertices and leave the remaining
vertices isolated. The lower bound relabels the construction on `Fin n`.
-/

namespace Rainbow6.Lower

open Finset
open Rainbow6.Charge (Rainbow)

abbrev Point := Fin 5 → ZMod 2
abbrev Color := Option (Fin 5)

/-- The antipodal direction is indexed by `none`. -/
def direction : Color → Point
  | none => fun _ => 1
  | some i => fun j => if j = i then 1 else 0

lemma card_point : Fintype.card Point = 32 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

lemma card_color : Fintype.card Color = 6 := by
  rw [Fintype.card_option, Fintype.card_fin]

private lemma direction_ne : ∀ a, direction a ≠ 0 := by decide

private lemma direction_injective : Function.Injective direction := by decide

private lemma step_back (x : Point) (a : Color) : (x + direction a) + direction a = x := by
  funext i
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- In every coordinate there is exactly one coordinate flip and one
antipodal flip. -/
lemma sum_directions : ∑ a, direction a = 0 := by
  rw [Fintype.sum_option]
  funext i
  have he : (∑ j : Fin 5, direction (some j)) i =
      ∑ j : Fin 5, (if i = j then (1 : ZMod 2) else 0) :=
    map_sum (Pi.evalAddMonoidHom (fun _ : Fin 5 => ZMod 2) i)
      (fun j => direction (some j)) univ
  rw [Pi.add_apply, he, Fintype.sum_ite_eq i (fun _ => (1 : ZMod 2))]
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

private lemma six_directions {xs : List Color} (hn : xs.Nodup) (hl : xs.length = 6) :
    (xs.map direction).sum = 0 := by
  have he : xs.toFinset = univ := eq_univ_of_card _ <|
    (List.toFinset_card_of_nodup hn).trans (hl.trans card_color.symm)
  rw [← List.sum_toFinset direction hn, he, sum_directions]

/-- `m` full cube blocks and `r` individual isolated vertices. -/
abbrev Vertex (m r : ℕ) := (Fin m × Point) ⊕ Fin r

variable {m r : ℕ}

private def block : Vertex m r → Fin m ⊕ Fin r
  | .inl p => .inl p.1
  | .inr i => .inr i

private def coord : Vertex m r → Point
  | .inl p => p.2
  | .inr _ => 0

private lemma identify {x y : Vertex m r} (hb : block x = block y)
    (hp : coord x = coord y) : x = y := by
  cases x <;> cases y <;> simp [block, coord] at *
  · exact Prod.ext hb hp
  · exact hb

/-- Two vertices in the same block are adjacent when their difference
is one of the six directions. -/
def graph (m r : ℕ) : SimpleGraph (Vertex m r) where
  Adj x y := block x = block y ∧ ∃ a : Color, coord x + direction a = coord y
  symm := ⟨by
    rintro x y ⟨hb, a, ha⟩
    refine ⟨hb.symm, a, ?_⟩
    rw [← ha, step_back]⟩
  loopless := ⟨by
    rintro x ⟨_, a, ha⟩
    exact direction_ne a (add_left_cancel (ha.trans (add_zero (coord x)).symm))⟩

instance (m r : ℕ) : DecidableRel (graph m r).Adj := fun x y =>
  inferInstanceAs (Decidable (block x = block y ∧ ∃ a : Color, coord x + direction a = coord y))

/-- Give each edge the unique direction taking its first endpoint to its
second. Nonedge values play no role. -/
noncomputable def color (x y : Vertex m r) : Color :=
  if h : ∃ a : Color, coord x + direction a = coord y then h.choose else none

private lemma color_spec {x y : Vertex m r} (ha : (graph m r).Adj x y) :
    coord x + direction (color x y) = coord y := by
  unfold color
  rw [dite_eq_left ha.2]
  exact ha.2.choose_spec

theorem proper (x y z : Vertex m r) (hy : (graph m r).Adj x y)
    (hz : (graph m r).Adj x z) (he : color x y = color x z) : y = z := by
  apply identify (hy.1.symm.trans hz.1)
  rw [← color_spec hy, ← color_spec hz, he]

theorem symmetric (x y : Vertex m r) (ha : (graph m r).Adj x y) :
    color x y = color y x := by
  apply direction_injective
  apply add_left_cancel (a := coord y)
  rw [color_spec ha.symm, ← color_spec ha, step_back]

/-- Every walk using all six colors exactly once closes up. -/
theorem walk_closes (a b c d e f g : Vertex m r)
    (hw : [a,b,c,d,e,f,g].IsChain (graph m r).Adj)
    (hc : [color a b, color b c, color c d, color d e, color e f, color f g].Nodup) :
    a = g := by
  simp only [List.isChain_cons_cons] at hw
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hw
  apply identify
  · exact h₁.1.trans (h₂.1.trans (h₃.1.trans (h₄.1.trans (h₅.1.trans h₆.1))))
  · have hd := six_directions hc rfl
    calc
      coord a = coord a + 0 := (add_zero _).symm
      _ = coord a + ([color a b, color b c, color c d, color d e,
          color e f, color f g].map direction).sum := by rw [hd]
      _ = coord g := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ← add_assoc, color_spec h₁, color_spec h₂, color_spec h₃,
          color_spec h₄, color_spec h₅, color_spec h₆]

theorem no_six (a b c d e f g : Vertex m r) :
    ¬ Rainbow (graph m r) color [a,b,c,d,e,f,g] := by
  intro h
  have he := walk_closes a b c d e f g h.2.1 h.2.2
  exact (List.nodup_cons.mp h.1).1 (by simp [he])

private lemma full_neighbors (i : Fin m) (p : Point) :
    (graph m r).neighborFinset (.inl (i,p)) =
      univ.image (fun a : Color => Sum.inl (i,p + direction a)) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, mem_image]
  cases y with
  | inl y =>
    rcases y with ⟨j,q⟩
    simp [graph, block, coord]
  | inr y => simp [graph, block]

lemma full_degree (m r : ℕ) (x : Fin m × Point) :
    (graph m r).degree (.inl x) = 6 := by
  rcases x with ⟨i,p⟩
  have hi : Function.Injective (fun a : Color =>
      (Sum.inl (i,p + direction a) : Vertex m r)) := by
    intro a b he
    exact direction_injective (add_left_cancel (congrArg Prod.snd (Sum.inl.inj he)))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, full_neighbors,
    card_image_of_injective _ hi, card_univ, card_color]

lemma isolated_degree (m r : ℕ) (i : Fin r) :
    (graph m r).degree (.inr i) = 0 := by
  by_contra hn
  obtain ⟨y, hy⟩ := ((graph m r).degree_pos_iff_exists_adj _).mp (Nat.pos_of_ne_zero hn)
  cases y with
  | inl y =>
    have h := hy.1
    simp [block] at h
  | inr y =>
    have he : i = y := Sum.inr.inj hy.1
    subst y
    exact (graph m r).irrefl hy

/-- The edge count follows from the degree sum over all blocks. -/
theorem edge_count (m r : ℕ) : (graph m r).edgeFinset.card = 96 * m := by
  have he := (graph m r).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at he
  simp only [full_degree, isolated_degree, sum_const, nsmul_eq_mul, Nat.cast_id,
    card_univ, Fintype.card_prod, Fintype.card_fin, card_point, Nat.mul_zero, Nat.add_zero] at he
  omega

theorem vertex_count (n : ℕ) : Fintype.card (Vertex (n/32) (n%32)) = n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_point, Nat.mul_comm]
  exact Nat.div_add_mod n 32

/-- Relabeling an arbitrary induced copy preserves all three conditions
in the definition of a rainbow path. -/
private lemma map_rainbow {V W C : Type*} {G : SimpleGraph W} {f : V → W}
    (hf : Function.Injective f) {col : W → W → C} {xs : List V}
    (h : Rainbow (G.comap f) (fun a b => col (f a) (f b)) xs) :
    Rainbow G col (xs.map f) := by
  refine ⟨h.1.map hf, (List.isChain_map _).mpr h.2.1, ?_⟩
  have ht : (xs.map f).tail = xs.tail.map f := by cases xs <;> rfl
  rw [ht, List.zipWith_map]
  exact h.2.2

/-- For every n there is a properly edge-colored graph on Fin n with
96 times the number of full blocks as its edge count and no rainbow
path on seven vertices. -/
theorem lower_bound (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (col : Fin n → Fin n → Color),
      G.edgeFinset.card = 96 * (n / 32) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y) ∧
      (∀ v x, G.Adj v x → col v x = col x v) ∧
      (∀ a b c d e f g, ¬ Rainbow G col [a,b,c,d,e,f,g]) := by
  let E := (Fintype.equivFinOfCardEq (vertex_count n)).symm
  let J := graph (n/32) (n%32)
  let D : DecidableRel (J.comap E).Adj := fun a b =>
    inferInstanceAs (Decidable (J.Adj (E a) (E b)))
  refine ⟨J.comap E, D, (fun a b => color (E a) (E b)), ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap E J).card_edgeFinset_eq.trans (edge_count _ _)
  · intro v x y hx hy he
    exact E.injective (proper (E v) (E x) (E y) hx hy he)
  · intro v x hx
    exact symmetric (E v) (E x) hx
  · intro a b c d e f g hr
    exact no_six (E a) (E b) (E c) (E d) (E e) (E f) (E g)
      (map_rainbow (G := J) (col := color) E.injective hr)

/-- The construction is within 93 edges of three times the order. -/
theorem remainder (n : ℕ) :
    96 * (n / 32) + 3 * (n % 32) = 3 * n ∧ 3 * (n % 32) ≤ 93 := by omega

/-- At every multiple of 32 the construction attains exactly three
times the number of vertices. -/
theorem sharp_at_multiples (n : ℕ) (h : 32 ∣ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (col : Fin n → Fin n → Color),
      G.edgeFinset.card = 3 * n ∧
      (∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y) ∧
      (∀ v x, G.Adj v x → col v x = col x v) ∧
      (∀ a b c d e f g, ¬ Rainbow G col [a,b,c,d,e,f,g]) := by
  obtain ⟨G, D, col, hcnt, other⟩ := lower_bound n
  have he := (remainder n).1
  rw [Nat.mod_eq_zero_of_dvd h, Nat.mul_zero, Nat.add_zero] at he
  exact ⟨G, D, col, hcnt.trans he, other⟩

#print axioms lower_bound
#print axioms sharp_at_multiples

end Rainbow6.Lower

