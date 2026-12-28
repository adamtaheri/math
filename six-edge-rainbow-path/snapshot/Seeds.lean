import Model

/-!
# From the four initial states to structural restrictions

A forbidden configuration has a realization by naming the vertices and
colors on its witness path. These names need only be injective on the
initial segments used by the state. The palette itself can be arbitrary.
-/

namespace Rainbow6.Charge.Cert

private def names {α : Type*} (xs : List α) (fallback : α) (i : Nat) :=
  xs[i]?.getD fallback

private lemma names_inj {α : Type*} {xs : List α} (z : α) (h : xs.Nodup) :
    ∀ i j, i < xs.length → j < xs.length → names xs z i = names xs z j → i = j := by
  intro i j hi hj he
  unfold names at he
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at he
  exact (h.getElem_inj_iff (hi := hi) (hj := hj)).mp he

variable {V C : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {col : V → V → C}

private lemma needs (H : Minimal G col) {b : Config} {s : State} {v : Nat → V}
    (h₀ : 7 ≤ G.degree (v 0)) (hs : 6 ≤ G.degree (v b.special)) :
    ∀ i, i < s.n → b.need i ≤ G.degree (v i) := by
  intro i _
  unfold Config.need
  split
  · rename_i he
    exact he.symm ▸ h₀
  · split
    · rename_i he
      exact he.symm ▸ hs
    · exact H.minDegree (v i)

private lemma seven (H : Minimal G col) (w : List V) (h : w.length = 7) :
    ¬ Rainbow G col w := by
  obtain ⟨a, _, rfl, ha⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, _, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c, _, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d, _, rfl, hd⟩ := List.length_eq_succ_iff.mp hc
  obtain ⟨e, _, rfl, he⟩ := List.length_eq_succ_iff.mp hd
  obtain ⟨f, _, rfl, hf⟩ := List.length_eq_succ_iff.mp he
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hf
  exact H.noSix a b c d e f g

private lemma ban5 (H : Minimal G col) (v : V)
    (hn : ∀ a b c d e, ¬ Rainbow G col [v,a,b,c,d,e])
    (w : List V) (h : w.length = 7 ∨ (w.head? = some v ∧ w.length = 6)) :
    ¬ Rainbow G col w := by
  rcases h with h | ⟨h₀, h⟩
  · exact seven H w h
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp h₀
  have ht : tail.length = 5 := Nat.succ.inj h
  obtain ⟨a, _, rfl, ha⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨b, _, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c, _, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d, _, rfl, hd⟩ := List.length_eq_succ_iff.mp hc
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hd
  exact hn a b c d e

private lemma ban4 (H : Minimal G col) (v : V)
    (hn : ∀ a b c d, ¬ Rainbow G col [v,a,b,c,d])
    (w : List V) (h : w.length = 7 ∨ (w.head? = some v ∧ w.length = 5)) :
    ¬ Rainbow G col w := by
  rcases h with h | ⟨h₀, h⟩
  · exact seven H w h
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp h₀
  have ht : tail.length = 4 := Nat.succ.inj h
  obtain ⟨a, _, rfl, ha⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨b, _, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c, _, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hc
  exact hn a b c d

/-- A high vertex cannot start a rainbow five-edge path. -/
theorem noFive_of_unseen (H : Minimal G col) (sA : Unseen G col ⟨6,0⟩ path5) :
    ∀ v a b c d e, 7 ≤ G.degree v → ¬ Rainbow G col [v,a,b,c,d,e] := by
  intro v a b c d e hv hp
  obtain ⟨hvs, ha, hcs⟩ := hp
  simp only [List.isChain_cons_cons] at ha
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := ha
  let vs := [v,a,b,c,d,e]
  let cs := [col v a, col a b, col b c, col c d, col d e]
  have hc : cs.Nodup := hcs
  apply sA (names vs v) (names cs (col v a))
  refine ⟨names_inj v hvs, names_inj (col v a) hc, ?_, ?_, ?_⟩
  · intro i j r hm
    simp only [path5, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨by decide, by decide, by decide, h₁, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₂, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₃, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₄, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₅, rfl⟩
  · exact needs H (v := names vs v) (b := ⟨6,0⟩) (s := path5) hv (Nat.le_of_succ_le hv)
  · intro w hw
    exact seven H w (hw.elim id And.right)

/-- The far end of a rainbow four-edge path starting high is low. -/
theorem fourEnd_of_unseen (H : Minimal G col) (sB : Unseen G col ⟨5,4⟩ path4)
    (A : ∀ v a b c d e, 7 ≤ G.degree v → ¬ Rainbow G col [v,a,b,c,d,e]) :
    ∀ v a b c d, 7 ≤ G.degree v → Rainbow G col [v,a,b,c,d] → G.degree d ≤ 5 := by
  intro v a b c d hv hp
  by_contra hn
  have hd : 6 ≤ G.degree d := Nat.lt_of_not_le hn
  obtain ⟨hvs, ha, hcs⟩ := hp
  simp only [List.isChain_cons_cons] at ha
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := ha
  let vs := [v,a,b,c,d]
  let cs := [col v a, col a b, col b c, col c d]
  have hc : cs.Nodup := hcs
  apply sB (names vs v) (names cs (col v a))
  refine ⟨names_inj v hvs, names_inj (col v a) hc, ?_, ?_, ?_⟩
  · intro i j r hm
    simp only [path4, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨by decide, by decide, by decide, h₁, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₂, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₃, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₄, rfl⟩
  · exact needs H (v := names vs v) (b := ⟨5,4⟩) (s := path4) hv hd
  · exact ban5 H v (fun i j k l m => A v i j k l m hv)

/-- If the second vertex of a rainbow five-edge path is high, its first
vertex is low. We put the second vertex at index zero and rotate the list
of edge labels by the same amount. -/
theorem nearEnd_of_unseen (H : Minimal G col) (sC : Unseen G col ⟨5,5⟩ pathC)
    (A : ∀ v a b c d e, 7 ≤ G.degree v → ¬ Rainbow G col [v,a,b,c,d,e]) :
    ∀ x v a b c d, 7 ≤ G.degree v → Rainbow G col [x,v,a,b,c,d] → G.degree x ≤ 5 := by
  intro x v a b c d hv hp
  by_contra hn
  have hx : 6 ≤ G.degree x := Nat.lt_of_not_le hn
  obtain ⟨hvs, ha, hcs⟩ := hp
  simp only [List.isChain_cons_cons] at ha
  obtain ⟨h₀, h₁, h₂, h₃, h₄, _⟩ := ha
  let vs := [v,a,b,c,d,x]
  let cs := [col v a, col a b, col b c, col c d, col x v]
  have hvr : vs.Nodup := (List.nodup_append_comm (l₁ := [x]) (l₂ := [v,a,b,c,d])).mp hvs
  have hcr : cs.Nodup := (List.nodup_append_comm (l₁ := [col x v])
    (l₂ := [col v a, col a b, col b c, col c d])).mp hcs
  apply sC (names vs v) (names cs (col v a))
  refine ⟨names_inj v hvr, names_inj (col v a) hcr, ?_, ?_, ?_⟩
  · intro i j r hm
    simp only [pathC, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨by decide, by decide, by decide, h₀, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₁, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₂, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₃, rfl⟩
    · exact ⟨by decide, by decide, by decide, h₄, rfl⟩
  · exact needs H (v := names vs v) (b := ⟨5,5⟩) (s := pathC) hv hx
  · exact ban5 H v (fun i j k l m => A v i j k l m hv)

/-- A high vertex starting no rainbow four-edge path has only low neighbors. -/
theorem noFour_of_unseen (H : Minimal G col) (sD : Unseen G col ⟨4,1⟩ spoke) :
    ∀ v, 7 ≤ G.degree v → (∀ a b c d, ¬ Rainbow G col [v,a,b,c,d]) →
    ∀ x, G.Adj v x → G.degree x ≤ 5 := by
  intro v hv hno x ha
  by_contra hn
  have hx : 6 ≤ G.degree x := Nat.lt_of_not_le hn
  have hvs : [v,x].Nodup := by simp [ha.ne]
  have hcs : [col v x].Nodup := by simp
  apply sD (names [v,x] v) (names [col v x] (col v x))
  refine ⟨names_inj v hvs, names_inj (col v x) hcs, ?_, ?_, ?_⟩
  · intro i j r hm
    simp only [spoke, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩
    exact ⟨by decide, by decide, by decide, ha, rfl⟩
  · exact needs H (v := names [v,x] v) (b := ⟨4,1⟩) (s := spoke) hv hx
  · exact ban4 H v hno

/-- Excluding the four seeds implies exactly the local restrictions used
in the counting proof. The first exclusion supplies the additional ban
needed when constructing the second and third realizations. -/
theorem restrictions_of_seeds (H : Minimal G col)
    (a : Unseen G col ⟨6,0⟩ path5)
    (b : Unseen G col ⟨5,4⟩ path4)
    (c : Unseen G col ⟨5,5⟩ pathC)
    (d : Unseen G col ⟨4,1⟩ spoke) : Restrictions G col := by
  have A := noFive_of_unseen H a
  exact ⟨H.toGround, A, fourEnd_of_unseen H b A, nearEnd_of_unseen H c A,
    noFour_of_unseen H d⟩

#print axioms restrictions_of_seeds

end Rainbow6.Charge.Cert
