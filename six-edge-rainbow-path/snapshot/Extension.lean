import Row

/-!
# Soundness of an uncovered edge extension

A vertex or color already in a realization keeps its label. Otherwise we
assign the next available label. The two assignments are independent.
-/

namespace Rainbow6.Charge.Cert

/-- Extend an injective initial segment by naming one value. -/
private lemma label {α : Type*} (f : Nat → α) (n : Nat) (a : α)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ∃ y : Nat, ∃ g : Nat → α, y ≤ n ∧ g y = a ∧ (∀ i, i < n → g i = f i) ∧
      ∀ i j, i < max n (y+1) → j < max n (y+1) → g i = g j → i = j := by
  by_cases seen : ∃ i, i < n ∧ f i = a
  · obtain ⟨i, hi, ha⟩ := seen
    refine ⟨i, f, hi.le, ha, fun _ _ => rfl, ?_⟩
    rw [max_eq_left (show i + 1 ≤ n from hi)]
    exact inj
  · let g := fun i => if i < n then f i else a
    have old (i : Nat) (hi : i < n) : g i = f i := ite_eq_left hi
    have fresh : g n = a := ite_eq_right (lt_irrefl n)
    refine ⟨n, g, le_rfl, fresh, old, ?_⟩
    intro i j hi hj eq
    by_cases h₁ : i < n
    · by_cases h₂ : j < n
      · exact inj i j h₁ h₂ ((old i h₁).symm.trans (eq.trans (old j h₂)))
      · have hjn : j = n := by omega
        subst j
        exact (seen ⟨i, h₁, (old i h₁).symm.trans (eq.trans fresh)⟩).elim
    · by_cases h₂ : j < n
      · have hin : i = n := by omega
        subst i
        exact (seen ⟨j, h₂, (old j h₂).symm.trans (eq.symm.trans fresh)⟩).elim
      · omega

variable {V C : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
variable {b : Config} {s : State} {v : Nat → V} {c : Nat → C} {r : Row} {t : V}

/-- An edge of the same color cannot meet either endpoint of the new
edge. Properness would identify the two edges, whereas the old neighbor
is covered and the new one is not. -/
private lemma disjoint_endpoint (H : Minimal G col) (R : Real G col b s v c)
    (hx : r.x < s.n) (ht : G.Adj (v r.x) t) (hty : t ∉ r.ys.map v)
    {y : Nat} (name : y < s.n → v y = t)
    {i j : Nat} (hi : i < s.n) (hj : j < s.n) (he : G.Adj (v i) (v j))
    (eq : col (v i) (v j) = col (v r.x) t)
    (covered : (i = r.x → j ∈ r.ys) ∧ (j = r.x → i ∈ r.ys)) :
    i ≠ r.x ∧ i ≠ y := by
  constructor
  · intro h
    have hm := covered.1 h
    subst i
    exact hty (List.mem_map.mpr ⟨j, hm, H.proper _ _ _ he ht eq⟩)
  · intro h
    subst i
    have hyt := name hi
    rw [hyt] at he eq
    have heq := H.proper t _ _ he ht.symm (eq.trans (H.symm _ _ ht))
    have hjx := R.injV j r.x hj hx heq
    exact hty (List.mem_map.mpr ⟨y, covered.2 hjx, hyt⟩)

/-- Every actual incident edge missed by a bounded row is represented
in one of the legal child states. -/
theorem step_sound (H : Minimal G col) (R : Real G col b s v c) (hs : b.special < s.n)
    (hx : r.x < s.n) (hy : ∀ y ∈ r.ys, y < s.n) (hc : ∀ z ∈ r.cs, z < s.k)
    (ht : G.Adj (v r.x) t) (hty : t ∉ r.ys.map v) (htc : col (v r.x) t ∉ r.cs.map c)
    (ha : ∀ i j a, (i,j,a) ∈ s.es → (i = r.x → j ∈ r.ys) ∧ (j = r.x → i ∈ r.ys)) :
    ∃ y z, y ≤ s.n ∧ z ≤ s.k ∧ y ≠ r.x ∧ y ∉ r.ys ∧ z ∉ r.cs ∧
      (∀ i j a, (i,j,a) ∈ s.es → a = z → i ≠ r.x ∧ j ≠ r.x ∧ i ≠ y ∧ j ≠ y) ∧
      ∃ v' c', Real G col b (s.add r.x y z) v' c' := by
  obtain ⟨y, v', hyb, hyt, oldv, injv⟩ := label v s.n t R.injV
  obtain ⟨z, c', hzb, hzt, oldc, injc⟩ := label c s.k (col (v r.x) t) R.injC
  have nameY (h : y < s.n) : v y = t := (oldv y h).symm.trans hyt
  have nameZ (h : z < s.k) : c z = col (v r.x) t := (oldc z h).symm.trans hzt
  have hny : y ≠ r.x := by
    intro h
    subst y
    exact ht.ne (nameY hx)
  have hey : y ∉ r.ys := fun h => hty (List.mem_map.mpr ⟨y, h, nameY (hy y h)⟩)
  have hez : z ∉ r.cs := fun h => htc (List.mem_map.mpr ⟨z, h, nameZ (hc z h)⟩)
  refine ⟨y, z, hyb, hzb, hny, hey, hez, ?_, v', c', ?_⟩
  · intro i j a h haj
    subst a
    obtain ⟨hi, hj, hz, he, hcol⟩ := R.edges i j z h
    have eq := hcol.trans (nameZ hz)
    have cover := ha i j z h
    obtain ⟨hix, hiy⟩ := disjoint_endpoint H R hx ht hty nameY hi hj he eq cover
    obtain ⟨hjx, hjy⟩ := disjoint_endpoint H R hx ht hty nameY hj hi he.symm
      ((H.symm _ _ he).symm.trans eq) cover.symm
    exact ⟨hix, hjx, hiy, hjy⟩
  · refine ⟨injv, injc, ?_, ?_, ?_⟩
    · intro i j a h
      simp only [State.add, List.mem_cons, Prod.mk.injEq] at h
      simp only [State.add]
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · rw [oldv _ hx, hyt, hzt]
        exact ⟨by omega, by omega, by omega, ht, rfl⟩
      · obtain ⟨hi, hj, haz, he, hcol⟩ := R.edges i j a h
        rw [oldv _ hi, oldv _ hj, oldc _ haz]
        exact ⟨by omega, by omega, by omega, he, hcol⟩
    · intro i hi
      by_cases old : i < s.n
      · rw [oldv _ old]
        exact R.need i old
      · have hn : i ≠ 0 := by omega
        have hns : i ≠ b.special := by omega
        simpa [Config.need, hn, hns] using H.minDegree (v' i)
    · intro w hw
      rw [oldv 0 (by omega)] at hw
      exact R.ban w hw

end Rainbow6.Charge.Cert

