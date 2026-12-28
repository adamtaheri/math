import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! Disjoint planar cells and the comparison of discrete hits with four-dimensional volume. -/

open MeasureTheory
open scoped Classical
noncomputable section
namespace Grid2

abbrev Point := ℝ × ℝ

def Integral (S : Finset Point) : Prop :=
  ∀ p ∈ S, (∃ x : ℤ, p.1 = x) ∧ ∃ y : ℤ, p.2 = y

def Enlarges (S T : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ i j : ℤ, i.natAbs ≤ 1 → j.natAbs ≤ 1 →
    p + ((i : ℝ), (j : ℝ)) ∈ T

/-- Use the lower-left corner to index a half-open unit square. -/
def cell (p : Point) : Set Point :=
  Set.Ico p.1 (p.1 + 1) ×ˢ Set.Ico p.2 (p.2 + 1)

def Tiles (S : Finset Point) : Set Point := ⋃ p ∈ S, cell p

def SetSum (A B C : Set Point) : Set (Point × Point) :=
  {p : Point × Point | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 ∈ C}

theorem measurable_cell (p : Point) : MeasurableSet (cell p) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem measurable_tiles (S : Finset Point) : MeasurableSet (Tiles S) :=
  MeasurableSet.biUnion S.countable_toSet fun p _ => measurable_cell p

theorem measurable_setSum {A B C : Set Point}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    MeasurableSet (SetSum A B C) :=
  (hA.preimage measurable_fst).inter
    ((hB.preimage measurable_snd).inter (hC.preimage (measurable_fst.add measurable_snd)))

theorem volume_cell (p : Point) : volume (cell p) = 1 := by
  rw [cell,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  simp

private theorem coordinate_unique {x y t : ℝ}
    (ix : ∃ i : ℤ, x = i) (iy : ∃ j : ℤ, y = j)
    (hx : t ∈ Set.Ico x (x+1)) (hy : t ∈ Set.Ico y (y+1)) : x = y := by
  obtain ⟨i,rfl⟩ := ix
  obtain ⟨j,rfl⟩ := iy
  have hi : i < j+1 := by exact_mod_cast hx.1.trans_lt hy.2
  have hj : j < i+1 := by exact_mod_cast hy.1.trans_lt hx.2
  rw [show i = j by omega]

private theorem cell_unique {S : Finset Point} (hS : Integral S)
    {p q t : Point} (hp : p ∈ S) (hq : q ∈ S)
    (ht : t ∈ cell p) (hu : t ∈ cell q) : p = q :=
  Prod.ext (coordinate_unique (hS p hp).1 (hS q hq).1 ht.1 hu.1)
    (coordinate_unique (hS p hp).2 (hS q hq).2 ht.2 hu.2)

theorem volume_tiles {S : Finset Point} (hS : Integral S) :
    volume (Tiles S) = S.card := by
  have dis : (S : Set Point).PairwiseDisjoint cell := by
    intro p hp q hq ne
    exact Set.disjoint_left.mpr fun _ h k => ne (cell_unique hS hp hq h k)
  rw [Tiles,measure_biUnion_finset dis (fun p _ => measurable_cell p)]
  simp [volume_cell]

theorem area_tiles {S : Finset Point} (hS : Integral S) :
    volume.real (Tiles S) = S.card := by
  rw [Measure.real,volume_tiles hS,ENNReal.toReal_natCast]

/-- The carry in the sum of two unit intervals is zero or one.
At the right endpoint of the first interval one uses the second. -/
private theorem carry {a b u v : ℝ}
    (hu : u ∈ Set.Ico a (a+1)) (hv : v ∈ Set.Ico b (b+1)) :
    ∃ i : ℤ, i.natAbs ≤ 1 ∧ u+v ∈ Set.Ico (a+b+i) (a+b+i+1) := by
  by_cases h : u+v < a+b+1
  · refine ⟨0,by decide,?_⟩
    simp only [Int.cast_zero,add_zero,Set.mem_Ico]
    exact ⟨add_le_add hu.1 hv.1,h⟩
  · refine ⟨1,by decide,?_⟩
    simp only [Int.cast_one,Set.mem_Ico]
    exact ⟨le_of_not_gt h,by linarith only [hu.2,hv.2]⟩

theorem add_mem_tiles {C T : Finset Point} (hT : Enlarges C T)
    {a b u v : Point} (h : a+b ∈ C) (hu : u ∈ cell a) (hv : v ∈ cell b) :
    u+v ∈ Tiles T := by
  obtain ⟨i,hi,xi⟩ := carry hu.1 hv.1
  obtain ⟨j,hj,yj⟩ := carry hu.2 hv.2
  exact Set.mem_iUnion₂.mpr ⟨_,hT (a+b) h i j hi hj,xi,yj⟩

private def pairCell (p : Point × Point) := cell p.1 ×ˢ cell p.2

private theorem volume_pairCell (p : Point × Point) : volume (pairCell p) = 1 := by
  rw [pairCell,Measure.volume_eq_prod,Measure.prod_prod,volume_cell,volume_cell,one_mul]

private theorem volume_pairs {A B : Finset Point} {P : Finset (Point × Point)}
    (hA : Integral A) (hB : Integral B) (sub : P ⊆ A ×ˢ B) :
    volume (⋃ p ∈ P, pairCell p) = P.card := by
  have dis : (P : Set (Point × Point)).PairwiseDisjoint pairCell := by
    intro p hp q hq ne
    obtain ⟨pa,pb⟩ := Finset.mem_product.mp (sub hp)
    obtain ⟨qa,qb⟩ := Finset.mem_product.mp (sub hq)
    exact Set.disjoint_left.mpr fun _ h k => ne (Prod.ext
      (cell_unique hA pa qa h.1 k.1) (cell_unique hB pb qb h.2 k.2))
  have meas (p : Point × Point) : MeasurableSet (pairCell p) :=
    (measurable_cell p.1).prod (measurable_cell p.2)
  rw [measure_biUnion_finset dis (fun p _ => meas p)]
  simp [volume_pairCell]

theorem volume_setSum_ne_top {A B : Finset Point} (hA : Integral A) (hB : Integral B)
    (W : Set Point) : volume (SetSum (Tiles A) (Tiles B) W) ≠ ⊤ := by
  have sub : SetSum (Tiles A) (Tiles B) W ⊆ Tiles A ×ˢ Tiles B :=
    fun _ h => ⟨h.1,h.2.1⟩
  apply measure_ne_top_of_subset sub
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_tiles hA,volume_tiles hB]
  finiteness

/-- Each ordered hit contributes a full disjoint product of two cells.
The enlarged third role absorbs both coordinate carries. -/
theorem count_le_volume {A B C T : Finset Point} (hA : Integral A) (hB : Integral B)
    (hT : Enlarges C T) :
    volume.real (SetSum (Tiles A) (Tiles B) (Tiles T)) ≥
      (((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C).card : ℝ) := by
  let P := (A ×ˢ B).filter fun p => p.1+p.2 ∈ C
  have sub : (⋃ p ∈ P, pairCell p) ⊆ SetSum (Tiles A) (Tiles B) (Tiles T) := by
    intro z hz
    obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨e,s⟩ := Finset.mem_filter.mp hp
    obtain ⟨pa,pb⟩ := Finset.mem_product.mp e
    exact ⟨Set.mem_iUnion₂.mpr ⟨p.1,pa,h.1⟩,
      Set.mem_iUnion₂.mpr ⟨p.2,pb,h.2⟩,add_mem_tiles hT s h.1 h.2⟩
  have bound := ENNReal.toReal_mono (volume_setSum_ne_top hA hB (Tiles T)) (measure_mono sub)
  have inc : P ⊆ A ×ˢ B := Finset.filter_subset _ _
  rw [volume_pairs hA hB inc,ENNReal.toReal_natCast] at bound
  exact bound


end Grid2
end

