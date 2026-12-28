import Prover

/-!
# Packed rainbow witnesses

One edge uses the low twelve bits of a word, ordered vertex, color, vertex.
Successive edges share the intervening vertex. The edge table records only
triples whose entries fit four bits each. Larger labels are ignored here,
so they cannot create spurious witnesses. The proof of soundness puts no
limit on the graph or on the palette.
-/

namespace Rainbow6.Charge.Cert.Speed
open Rainbow6.Charge.Cert

private lemma unpack (w : Nat) :
    Nat.mod w 4096 = tag (Nat.mod w 16) (Nat.mod (Nat.shiftRight w 8) 16)
      (Nat.mod (Nat.shiftRight w 4) 16) := by
  change w % 4096 = w % 16 + ((((w >>> 4) % 16) <<< 4) + (((w >>> 8) % 16) <<< 8))
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private lemma tag_eq {a b c i j z : Nat}
    (ha : a ≤ 15) (_hb : b ≤ 15) (hc : c ≤ 15)
    (hi : i < 16) (_hj : j < 16) (hz : z < 16)
    (e : tag a b c = tag i j z) : a = i ∧ b = j ∧ c = z := by
  change a + ((c <<< 4) + (b <<< 8)) = i + ((z <<< 4) + (j <<< 8)) at e
  simp only [Nat.shiftLeft_eq] at e
  omega

private lemma table_sound {es : List Edge} {i j z : Nat}
    (hi : i < 16) (hj : j < 16) (hz : z < 16)
    (h : (table es).testBit (tag i j z) = true) :
    (i,j,z) ∈ es ∨ (j,i,z) ∈ es := by
  induction es with
  | nil => simp [table] at h
  | cons e es ih =>
    rcases e with ⟨a,b,c⟩
    rw [table] at h
    have lift (h' : (table es).testBit (tag i j z) = true) :
        (i,j,z) ∈ (a,b,c) :: es ∨ (j,i,z) ∈ (a,b,c) :: es :=
      (ih h').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, Nat.ble_eq] at ok
      obtain ⟨⟨ha, hb⟩, hc⟩ := ok
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq',
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with e | e | h'
      · obtain ⟨rfl, rfl, rfl⟩ := tag_eq ha hb hc hi hj hz e
        exact Or.inl List.mem_cons_self
      · obtain ⟨rfl, rfl, rfl⟩ := tag_eq hb ha hc hi hj hz e
        exact Or.inr List.mem_cons_self
      · exact lift h'
    · exact lift h

variable {V C : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
  {b : Config} {s : State} {v : Nat → V} {c : Nat → C}

private lemma read_edge (H : Minimal G col) (R : Real G col b s v c) {w : Nat}
    (h : (table s.es).testBit (Nat.mod w 4096) = true) :
    Nat.mod (Nat.shiftRight w 8) 16 < s.n ∧ Nat.mod (Nat.shiftRight w 4) 16 < s.k ∧
    G.Adj (v (Nat.mod w 16)) (v (Nat.mod (Nat.shiftRight w 8) 16)) ∧
    col (v (Nat.mod w 16)) (v (Nat.mod (Nat.shiftRight w 8) 16)) =
      c (Nat.mod (Nat.shiftRight w 4) 16) := by
  rw [unpack] at h
  rcases table_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) h with he | he
  · exact (R.edges _ _ _ he).2
  · obtain ⟨h₁, _, h₂, adj, eq⟩ := R.edges _ _ _ he
    exact ⟨h₁, h₂, adj.symm, (H.symm _ _ adj.symm).trans eq⟩

private lemma set_mark {m x y : Nat} (h : m.testBit x = true ∨ y = x) :
    (Nat.lor m (Nat.shiftLeft 1 y)).testBit x = true := by
  simpa only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq',
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] using h

private lemma test_sound (H : Minimal G col) (R : Real G col b s v c)
    {w n vs cs : Nat} (hw : Nat.mod w 16 < s.n)
    (h : test (table s.es) n w vs cs = true) :
    ∃ xs : List V, xs.length = n ∧ Rainbow G col (v (Nat.mod w 16) :: xs) ∧
      (∀ i, i < s.n → vs.testBit i = true → v i ∉ v (Nat.mod w 16) :: xs) ∧
      ∀ z, z < s.k → cs.testBit z = true →
        c z ∉ List.zipWith col (v (Nat.mod w 16) :: xs) xs := by
  induction n generalizing w vs cs with
  | zero =>
    simp only [test, Bool.not_eq_true'] at h
    refine ⟨[], rfl, by simp [Rainbow], ?_, by simp⟩
    intro i hi hb
    simp only [List.mem_singleton]
    intro e
    have eq := R.injV i _ hi hw e
    rw [eq, h] at hb
    contradiction
  | succ n ih =>
    simp only [test, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨he, hv⟩, hc⟩, ht⟩ := h
    obtain ⟨hw', hz, adj, eq⟩ := read_edge H R he
    obtain ⟨xs, len, ⟨nd, ch, ndc⟩, nvs, ncs⟩ := ih hw' ht
    refine ⟨v (Nat.mod (Nat.shiftRight w 8) 16) :: xs, by simp [len], ?_, ?_, ?_⟩
    · refine ⟨List.nodup_cons.mpr ⟨nvs _ hw (set_mark (.inr rfl)), nd⟩,
        List.isChain_cons_cons.mpr ⟨adj, ch⟩, ?_⟩
      rw [List.tail_cons, List.zipWith_cons_cons, eq]
      exact List.nodup_cons.mpr ⟨ncs _ hz (set_mark (.inr rfl)), ndc⟩
    · intro i hi hb hm
      rcases List.mem_cons.mp hm with e | em
      · rw [R.injV _ _ hi hw e, hv] at hb
        contradiction
      · exact nvs _ hi (set_mark (.inl hb)) em
    · intro z hzb hb hm
      rw [List.zipWith_cons_cons, eq] at hm
      rcases List.mem_cons.mp hm with e | em
      · rw [R.injC _ _ hzb hz e, hc] at hb
        contradiction
      · exact ncs _ hzb (set_mark (.inl hb)) em

theorem blocked_sound (H : Minimal G col) (R : Real G col b s v c)
    {w n : Nat} (h : blocked b s w n = true) : False := by
  simp only [blocked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨hw, hl⟩, ht⟩ := h
  obtain ⟨xs, len, hr, _, _⟩ := test_sound H R hw ht
  refine R.ban _ ?_ hr
  rcases hl with rfl | ⟨hn, hv⟩
  · exact Or.inl (by simp [len])
  · exact Or.inr (by simp [hv, len, hn])

variable [DecidableEq C]

/-- The list of references is discharged by ordinary Lean proofs. -/
def Solved (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → V → C)
    (b : Config) (xs : List State) : Prop := ∀ s ∈ xs, Unseen G col b s

omit [DecidableEq V] [DecidableEq C] in
theorem empty : Solved G col b [] := by
  intro t h
  simp at h

omit [DecidableEq V] [DecidableEq C] in
theorem next {xs : List State} (h : Unseen G col b s) (hs : Solved G col b xs) :
    Solved G col b (s :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h'
  · exact h
  · exact hs t h'

omit [DecidableEq V] [DecidableEq C] in
private lemma ref_sound {xs : List State} {idx : Nat} (hs : Solved G col b xs)
    (h : refOK xs idx s = true) : Unseen G col b s := by
  unfold refOK at h
  cases e : xs[idx]? with
  | none => simp [e] at h
  | some t =>
    simp only [e, Bool.and_eq_true, beq_iff_eq] at h
    have eq : s = t := by
      cases s
      cases t
      simp_all
    exact eq.symm ▸ hs t (List.mem_of_getElem? e)

/-- An accepted proof tree rules out every realization of its root. -/
theorem check_sound {data n i j : Nat} {children : List State} (H : Minimal G col)
    (h : check b children data n s i = some j) (hs : Solved G col b children) : Unseen G col b s := by
  induction n generalizing i j s with
  | zero => simp [check] at h
  | succ n ih =>
    intro v c R
    simp only [check] at h
    split at h
    · split at h
      · exact ref_sound hs (by assumption) v c R
      · contradiction
    split at h
    · split at h
      · exact blocked_sound H R (by assumption)
      · contradiction
    · split at h
      · rename_i ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨t, ht, v', c', hr⟩ := branch_sound H R ok.1.1 ok.1.2 ok.2
        obtain ⟨i', j', h'⟩ := consumed h t ht
        exact ih h' v' c' hr
      · contradiction

end Rainbow6.Charge.Cert.Speed
