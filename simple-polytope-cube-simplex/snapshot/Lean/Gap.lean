import Average
import Matching
import Baseline

namespace Kalai.Cell
open Finset

variable {P : Cell} {r i j c : ℕ}

private theorem lift_bound (h : P.Valid (r+1)) (a b : ℕ)
    (kids : ∀ i ∈ P.L, a * 2^r ≤ b * (P.sub i).W) :
    a * 2^(r+1) ≤ b * P.W := by
  obtain ⟨v,hv⟩ := h.ne
  have pos : 0 < P.L.card := by
    have := card_le_card (row_sub hv)
    rw [h.rank v hv] at this
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 2 * (∑ _ ∈ P.L, a * 2^r) := by
      rw [sum_const_nat fun _ _ => rfl, pow_succ]
      ring
    _ ≤ 2 * ∑ i ∈ P.L, b * (P.sub i).W := Nat.mul_le_mul_left _ (sum_le_sum kids)
    _ = b * (2 * ∑ i ∈ P.L, (P.sub i).W) := by rw [← mul_sum]; ring
    _ ≤ b * (P.L.card * P.W) := Nat.mul_le_mul_left _ (average h)
    _ = _ := by ring

theorem lower (h : P.Valid r) : 2^r ≤ P.W := by
  induction r generalizing P with
  | zero =>
    obtain ⟨x,hx⟩ := h.ne
    have hm := P.mass_mono (singleton_subset_iff.mpr hx)
    rw [pow_zero]
    apply le_trans _ hm
    simpa [mass] using positive_weight (P.lab x) (P.D x)
  | succ r ih =>
    simpa only [one_mul] using lift_bound h 1 1 fun i hi => by
      simpa only [one_mul] using ih (h.sub hi)

private theorem ridge (h : P.Valid (r+1)) (hne : i ≠ j)
    (hmeet : ∃ x ∈ P.V, i ∈ P.D x ∧ j ∈ P.D x) :
    2^(r+1) ≤ 4 * P.mass ((P.sub i).sub j).V := by
  obtain ⟨x,hx,hi,hj⟩ := hmeet
  have ha := h.sub (row_sub hx hi)
  have hb : j ∈ (P.sub i).D x := mem_row_sub.mpr ⟨hne.symm, hj⟩
  have hv : x ∈ (P.sub i).V := mem_sub.mpr ⟨hx,hi⟩
  cases r with
  | zero =>
    have hp := card_pos.mpr (show ((P.sub i).D x).Nonempty from ⟨j,hb⟩)
    rw [ha.rank x hv] at hp
    omega
  | succ t =>
    have hr := ha.sub (row_sub hv hb)
    have hm : 2^t ≤ P.mass ((P.sub i).sub j).V :=
      (lower hr).trans (((P.sub i).mass_child j _).trans (P.mass_child i _))
    rw [pow_succ, pow_succ]
    omega

/-- A ridge disjoint from the starting vertices and counted endpoints. -/
private theorem unused (h : P.Valid (r+1)) (hc : c ∈ P.L) (cb : (P.sub c).Cube)
    (hne : i ≠ j) (hmeet : ∃ x ∈ P.V, i ∈ P.D x ∧ j ∈ P.D x)
    (hce : ∀ x ∈ (P.sub c).V, i ∈ P.D x → j ∉ P.D x)
    (hge : ∀ x ∈ (P.sub c).V, P.lab x c ∉ (P.sub c).L →
      i ∈ P.D (P.go x c) → j ∉ P.D (P.go x c)) :
    5 * 2^(r+1) ≤ 4 * P.W := by
  have data : ∀ x ∈ ((P.sub i).sub j).V, x ∈ P.V ∧ i ∈ P.D x ∧ j ∈ P.D x := by
    intro x hx
    obtain ⟨hx,hj⟩ := mem_sub.mp hx
    obtain ⟨hx,hi⟩ := mem_sub.mp hx
    exact ⟨hx, hi, (mem_row_sub.mp hj).2⟩
  have hb := baseline h hc cb (E := ((P.sub i).sub j).V)
    (fun x hx => (data x hx).1)
    (fun x hx e => hce x hx (data x e).2.1 (data x e).2.2)
    (fun x hx hl e => hge x hx hl (data _ e).2.1 (data _ e).2.2)
  have hr := ridge h hne hmeet
  have hw := lower (h.sub hc)
  rw [cube_total (h.sub hc) cb] at hw
  rw [pow_succ] at hr ⊢
  omega

private theorem neighbor_ne (hi : i ∈ (P.sub c).L) : i ≠ c := by
  obtain ⟨_, _, hy⟩ := mem_L.mp hi
  exact (mem_row_sub.mp hy).1

private theorem misses (hne : i ≠ c) (hi : i ∉ (P.sub c).L) :
    Disjoint (P.sub c).V (P.sub i).V := by
  apply disjoint_left.mpr
  intro x hx he
  exact hi (row_sub hx (mem_row_sub.mpr ⟨hne,(mem_sub.mp he).2⟩))

private theorem cubical_child (h : P.Valid (r+1)) (hc : c ∈ P.L) (cb : (P.sub c).Cube)
    (hn : ¬ P.Cube) : 5 * 2^(r+1) ≤ 4 * P.W := by
  rcases obstruction h hc cb hn with ⟨i,hi,j,hj,hp,hne,hm⟩ | ⟨i,hi,hic,hi',j,hj,hjc,hj',hne⟩
  · apply unused h hc cb hne hm
    · intro x hx hxi hxj
      exact ((hp x hx).mp (mem_row_sub.mpr ⟨neighbor_ne hj,hxj⟩))
        (mem_row_sub.mpr ⟨neighbor_ne hi,hxi⟩)
    · intro x hx hl hxi hxj
      have hh := (exit_data h hx hl).2.2
      have hxi' := mem_inter.mpr ⟨hxi,hi⟩
      have hxj' := mem_inter.mpr ⟨hxj,hj⟩
      rw [hh] at hxi' hxj'
      exact (hp x hx).mp hxj' hxi'
  · have hci := misses hic hi'
    have hcj := misses hjc hj'
    by_cases hm : ∃ x ∈ P.V, i ∈ P.D x ∧ j ∈ P.D x
    · apply unused h hc cb hne hm
      · intro x hx hxi _
        exact disjoint_left.mp hci hx (mem_sub.mpr ⟨(mem_sub.mp hx).1,hxi⟩)
      · intro x hx _ hxi hxj
        obtain ⟨hxv,hxc⟩ := mem_sub.mp hx
        have he := (h.step x hxv c hxc).2.2
        rw [he] at hxi hxj
        have only {a : ℕ} (ha : a ∉ (P.sub c).L)
            (he' : a ∈ insert (P.lab x c) ((P.D x).erase c)) : a = P.lab x c := by
          rcases mem_insert.mp he' with hh|hh
          · exact hh
          · exact (ha (row_sub hx hh)).elim
        exact hne ((only hi' hxi).trans (only hj' hxj).symm)
    · have hij : Disjoint (P.sub i).V (P.sub j).V := by
        refine disjoint_left.mpr ?_
        intro x h1 h2
        exact hm ⟨x,(mem_sub.mp h1).1,(mem_sub.mp h1).2,(mem_sub.mp h2).2⟩
      have sv (a : ℕ) : (P.sub a).V ⊆ P.V := fun _ ha => (mem_sub.mp ha).1
      have ha := three_parts P (sv c) (sv i) (sv j) hci hcj hij
      have hb (a : ℕ) (hL : a ∈ P.L) : 2^r ≤ P.mass (P.sub a).V :=
        (lower (h.sub hL)).trans (P.mass_child a _)
      have := hb c hc
      have := hb i hi
      have := hb j hj
      rw [pow_succ]
      omega

/-- The uniform one-quarter relative gap for noncubes. -/
theorem gap (h : P.Valid r) (hn : ¬ P.Cube) : 5 * 2^r ≤ 4 * P.W := by
  induction r generalizing P with
  | zero =>
    exfalso
    apply hn
    intro i hi
    obtain ⟨x,hx,hix⟩ := mem_L.mp hi
    rw [card_eq_zero.mp (h.rank x hx)] at hix
    exact (notMem_empty i hix).elim
  | succ r ih =>
    by_cases hc : ∃ c ∈ P.L, (P.sub c).Cube
    · obtain ⟨c,hc,cb⟩ := hc
      exact cubical_child h hc cb hn
    · exact lift_bound h 5 4 fun i hi => ih (h.sub hi) (fun cb => hc ⟨i,hi,cb⟩)

end Kalai.Cell
