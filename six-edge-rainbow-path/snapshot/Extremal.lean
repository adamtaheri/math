import Main
import Lower
import Mathlib.Order.Lattice.Nat

/-!
# Unordered edges and the rainbow Turán number

The first statement uses a color function defined only on actual edges.
Its target is a list of seven vertices and an explicit list of six colors.
The second part gives the maximum formulation, including attainment.
-/
namespace Rainbow6
open Charge
universe u w

/-- A coloring of unordered edges, without any extension to non-edges.
This statement also works for empty color types. -/
theorem six_edges_unordered
    {V : Type u} {C : Type w} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : G.edgeSet → C)
    (proper : ∀ v x y (hx : G.Adj v x) (hy : G.Adj v y),
       f ⟨s(v,x),hx⟩ = f ⟨s(v,y),hy⟩ → x = y)
    (hex : 3 * Fintype.card V < G.edgeFinset.card) :
    ∃ v a b c d e t,
    ∃ (ha : G.Adj v a) (hb : G.Adj a b) (hc : G.Adj b c)
      (hd : G.Adj c d) (he : G.Adj d e) (ht : G.Adj e t),
      [v,a,b,c,d,e,t].Nodup ∧
      [f ⟨s(v,a),ha⟩, f ⟨s(a,b),hb⟩, f ⟨s(b,c),hc⟩,
       f ⟨s(c,d),hd⟩, f ⟨s(d,e),he⟩, f ⟨s(e,t),ht⟩].Nodup := by
  let col : V → V → Option C := fun a b => if h : G.Adj a b then some (f ⟨s(a,b),h⟩) else none
  have hp : ∀ v x y, G.Adj v x → G.Adj v y → col v x = col v y → x = y := by
    intro v x y hx hy eq
    apply proper v x y hx hy
    simpa only [col, dite_eq_left hx, dite_eq_left hy, Option.some.injEq] using eq
  have hs : ∀ v x, G.Adj v x → col v x = col x v := by
    intro v x hx
    have eq : (⟨s(v,x),hx⟩ : G.edgeSet) = ⟨s(x,v),hx.symm⟩ := Subtype.ext (Sym2.eq_swap)
    simp only [col, dite_eq_left hx, dite_eq_left hx.symm, eq]
  obtain ⟨v,a,b,c,d,e,t,hn,hp',hc'⟩ := six_edges hp hs hex
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hp'
  obtain ⟨ha,hb,hc,hd,he,ht⟩ := hp'
  refine ⟨v,a,b,c,d,e,t,ha,hb,hc,hd,he,ht,hn,?_⟩
  apply List.Nodup.of_map (f := some)
  simpa only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.tail_cons, col, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd, dite_eq_left he,
    dite_eq_left ht] using hc'

/-- All attainable sizes on n vertices. The palette ranges over arbitrary
small types. There is no uniform bound on its cardinality. -/
def sizes (n : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
    (C : Type) (col : Fin n → Fin n → C),
    G.edgeFinset.card = m ∧ PathFree G col}

noncomputable def rainbowTuran (n : ℕ) : ℕ := sSup (sizes n)

theorem cube_mem (n : ℕ) : 96 * (n / 32) ∈ sizes n := by
  obtain ⟨G,h,col,he,hp,hs,hn⟩ := Lower.lower_bound n
  exact ⟨G,h,_,col,he,hp,hs,hn⟩

theorem size_bound (n : ℕ) : 3 * n ∈ upperBounds (sizes n) := by
  rintro _ ⟨G,h,C,col,rfl,hf⟩
  simpa only [Fintype.card_fin] using upper hf

theorem attained (n : ℕ) : rainbowTuran n ∈ sizes n :=
  Nat.sSup_mem ⟨_, cube_mem n⟩ ⟨_, size_bound n⟩

theorem maximum (n : ℕ) : IsGreatest (sizes n) (rainbowTuran n) :=
  ⟨attained n, fun _ hm => le_csSup (s := sizes n) ⟨_, size_bound n⟩ hm⟩

theorem bounds (n : ℕ) :
    96 * (n / 32) ≤ rainbowTuran n ∧ rainbowTuran n ≤ 3 * n :=
  ⟨(maximum n).2 (cube_mem n), size_bound n (attained n)⟩

theorem uniform_gap (n : ℕ) : 3 * n - rainbowTuran n ≤ 93 := by
  have := bounds n
  omega

theorem exact_at_multiples (n : ℕ) (h : 32 ∣ n) : rainbowTuran n = 3 * n := by
  have := bounds n
  omega

#print axioms six_edges_unordered
#print axioms bounds
#print axioms maximum
#print axioms uniform_gap
#print axioms exact_at_multiples
end Rainbow6
