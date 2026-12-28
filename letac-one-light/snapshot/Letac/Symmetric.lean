module
public import Letac.Weak
public import Letac.AP.Trinomial
import Mathlib.Data.Finset.Sort

/-!
From a die with one light label and arbitrary units
to the coefficient equations with strictly increasing offsets.
-/
@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- Labels whose weight equals that of the least label. -/
def Die.units (A : Die) : Finset ℤ := A.s.filter fun i => A.x i = 1

@[simp] theorem Die.mem_units {A : Die} {i : ℤ} :
    i ∈ A.units ↔ i ∈ A.s ∧ A.x i = 1 := mem_filter

/-- Enumerate maximal labels from the two endpoints in increasing order. -/
private theorem Die.enumerate_units (A : Die) {p : ℕ} (hc : A.units.card = p+1)
    (htop : A.last ∈ A.units) :
    ∃ u : ℕ → ℤ, u 0 = 0 ∧ u p = A.last - A.base ∧
      (∀ i k : ℕ, i < k → k ≤ p → u i < u k) ∧
      A.units = (range (p+1)).image (fun i => A.base + u i) := by
  let f := A.units.orderEmbOfFin hc
  have hf (i : Fin (p+1)) : f i ∈ A.units := orderEmbOfFin_mem _ hc i
  let u := fun i : ℕ => if h : i ≤ p then f ⟨i,Nat.lt_succ_of_le h⟩ - A.base else 0
  have hu (i : ℕ) (hi : i ≤ p) : A.base + u i = f ⟨i,Nat.lt_succ_of_le hi⟩ := by
    simp [u, hi]
  have hzero : u 0 = 0 := by
    have hb : A.base ∈ A.units := Die.mem_units.mpr ⟨A.base_mem, A.x_base⟩
    have h0 := hu 0 (Nat.zero_le p)
    have hl := A.le_label (Die.mem_units.mp (hf ⟨0,Nat.zero_lt_succ p⟩)).1
    have hr : f ⟨0,Nat.zero_lt_succ p⟩ ≤ A.base := by
      unfold f
      rw [orderEmbOfFin_zero hc _]
      exact min'_le _ _ hb
    omega
  have hend : u p = A.last - A.base := by
    have h0 := hu p le_rfl
    have hl := A.label_le (Die.mem_units.mp (hf ⟨p,Nat.lt_succ_self p⟩)).1
    have hr : A.last ≤ f ⟨p,Nat.lt_succ_self p⟩ := by
      change A.last ≤ A.units.orderEmbOfFin hc ⟨p+1-1,by omega⟩
      rw [orderEmbOfFin_last hc (by omega)]
      exact le_max' _ _ htop
    omega
  have hinc (i k : ℕ) (hik : i < k) (hk : k ≤ p) : u i < u k := by
    apply lt_of_add_lt_add_left (a := A.base)
    rw [hu i (hik.le.trans hk), hu k hk]
    exact f.strictMono hik
  refine ⟨u, hzero, hend, hinc, ?_⟩
  · have hm : StrictMonoOn (fun i => A.base + u i) ↑(range (p+1)) :=
      fun i _ k hk hik => add_lt_add_right (hinc i k hik (Nat.le_of_lt_succ (mem_range.mp hk))) _
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [hu i (Nat.le_of_lt_succ (mem_range.mp hi))]
      exact hf _
    · rw [card_image_iff.mpr hm.injOn, card_range, hc]

variable {A B : Die}

/-- Convert flatness and a unique lighter label to coefficient equations. -/
theorem Flat.exists_raw (h : Flat A B) {l : ℤ} (hl : l ∈ A.s) (hlt : A.x l < 1)
    (huniq : ∀ j ∈ A.s, A.x j < 1 → j = l)
    (hc : 2 ≤ A.units.card) :
    ∃ W : Raw, W.p+1 = A.units.card ∧ 0 < W.u 1 ∧
      A.units = (range (W.p+1)).image (fun i => A.base + W.u i) ∧ W.t = l - A.base := by
  let p := A.units.card - 1
  have hp : 1 ≤ p := by omega
  have hcard : A.units.card = p+1 := by omega
  obtain ⟨u,hu0,hend,hinc,him⟩ := A.enumerate_units hcard
    (Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩)
  have hmem (i : ℕ) (hi : i ≤ p) : A.base + u i ∈ A.units := by
    rw [him]
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hne : l ∉ A.units := fun hl' => hlt.ne (Die.mem_units.mp hl').2
  have hsupport : A.s = insert l A.units := by
    ext j
    rw [mem_insert, Die.mem_units]
    constructor
    · intro hj
      rcases (h.normalize.left_le hj).lt_or_eq with hj' | hj'
      · exact Or.inl (huniq j hj hj')
      · exact Or.inr ⟨hj,hj'⟩
    · rintro (rfl | ⟨hj,-⟩)
      · exact hl
      · exact hj
  have hu1 : 0 < u 1 := by simpa [hu0] using hinc 0 1 Nat.zero_lt_one (by omega)
  refine ⟨{
    p := p
    hp := hp
    u := u
    t := l - A.base
    a := A.x l
    b := coeff B
    u0 := hu0
    inc := fun {i k} => hinc i k
    ht := ?_
    lt_end := ?_
    off := ?_
    ha := A.x_pos hl
    small := hlt
    b0 := by simp [coeff, B.base_mem]
    bn := by intro j; unfold coeff; split <;> [exact (B.x_pos ‹_›).le; exact le_rfl]
    bound := by intro j; unfold coeff; split <;> [exact h.normalize.right_le ‹_›; exact zero_le_one]
    neg := by
      intro j hj
      exact ite_eq_right (fun hm => by have := B.le_label hm; omega)
    finite := by
      refine ⟨B.last-B.base, fun j hj => ?_⟩
      exact ite_eq_right (fun hm => by have := B.label_le hm; omega)
    flat := ?_
  }, hcard.symm, hu1, him, rfl⟩
  · exact sub_pos.mpr ((A.le_label hl).lt_of_ne (fun he =>
      hne (he ▸ Die.mem_units.mpr ⟨A.base_mem,A.x_base⟩)))
  · rw [hend]
    exact sub_lt_sub_right ((A.label_le hl).lt_of_ne (fun he =>
      hne (he.symm ▸ Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩))) _
  · intro i hi he
    exact hne ((show A.base + u i = l by omega) ▸ hmem i hi)
  · intro n
    have hinj : Set.InjOn (fun i => A.base + u i) ↑(range (p+1)) :=
      card_image_iff.mp (by rw [← him, hcard, card_range])
    have he := h.array n
    rw [hsupport, sum_insert hne, him, sum_image hinj, add_comm] at he
    have heq : (∑ i ∈ range (p+1), A.x (A.base+u i) * coeff B (n-(A.base+u i-A.base))) =
        ∑ i ∈ range (p+1), coeff B (n-u i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(Die.mem_units.mp (hmem i (Nat.le_of_lt_succ (mem_range.mp hi)))).2,
        one_mul, add_sub_cancel_left]
    rwa [heq] at he

def Weak.toRaw (W : Weak) : Raw := { W with hp := le_trans (by decide : 1 ≤ 2) W.hp }

/-- Symmetry is now a consequence of the reversal argument. -/
def Raw.toWeak (D : Raw) (hp : 2 ≤ D.p) : Weak := { D with hp := hp, symm := D.symm }

theorem Flat.raw_of_unique (h : Flat A B)
    (hlight : ∃! i, i ∈ A.s ∧ A.x i < 1) :
    ∃ W : Raw, W.p+1 = A.units.card ∧ 0 < W.u 1 ∧
      A.units = (range (W.p+1)).image (fun i => A.base + W.u i) ∧
      ∀ i ∈ A.s, A.x i < 1 → W.t = i - A.base := by
  obtain ⟨l, ⟨hl,hlt⟩, huniq⟩ := hlight
  have hb : A.base ∈ A.units := Die.mem_units.mpr ⟨A.base_mem,A.x_base⟩
  have ht : A.last ∈ A.units := Die.mem_units.mpr ⟨A.last_mem,h.normalize.last_left⟩
  have hne : A.base ≠ A.last := by
    intro he
    have := A.label_le hl
    have := A.le_label hl
    rw [show l = A.base by omega,A.x_base] at hlt
    exact lt_irrefl _ hlt
  have hc : 2 ≤ A.units.card := by
    have hsub : ({A.base,A.last} : Finset ℤ) ⊆ A.units := by simp [insert_subset_iff,hb,ht]
    simpa [hne] using card_le_card hsub
  obtain ⟨W,hp,hu,him,hj⟩ := h.exists_raw hl hlt (fun i hi hi' => huniq i ⟨hi,hi'⟩) hc
  refine ⟨W,hp,hu,him,fun i hi hi' => ?_⟩
  rwa [huniq i ⟨hi,hi'⟩]

theorem Flat.exists_weak_of_unique (h : Flat A B)
    (hlight : ∃! i, i ∈ A.s ∧ A.x i < 1) :
    ∃ W : Weak, W.p+1 = A.units.card ∧ 0 < W.u 1 ∧
      A.units = (range (W.p+1)).image (fun i => A.base + W.u i) ∧
      ∀ i ∈ A.s, A.x i < 1 → W.t = i - A.base := by
  obtain ⟨W,hp,hu,him,hj⟩ := h.raw_of_unique hlight
  exact ⟨W.toWeak W.two_le,hp,hu,him,hj⟩

end Letac
