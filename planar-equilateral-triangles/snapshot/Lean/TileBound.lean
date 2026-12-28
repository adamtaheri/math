import Double
import Boundary
import Progressions

/-! A reduction to a continuous comparison for unions of unit tiles. -/
open Finset MeasureTheory
noncomputable section
namespace Equi

/-- Comparison for the volumes of three finite unions of lattice tiles.
The third coordinate of the relation is the sum of the first two. -/
def TileComparison : Prop :=
  ∀ A B C : Finset Plane,
    Grid2.Integral A → Grid2.Integral B → Grid2.Integral C →
    volume.real (Grid2.SetSum (Grid2.Tiles A) (Grid2.Tiles B) (Grid2.Tiles C)) ≤
      comparison * ((volume.real (Grid2.Tiles A) + volume.real (Grid2.Tiles B) +
        volume.real (Grid2.Tiles C))/3)^2

/-- Moving horizontally to zero shows that the central fiber contains
every second coordinate occurring after the two compressions. -/
theorem twice_second {S : Finset Plane} {u v : ℕ} (h : budget S u v) :
    ((twice S).image Prod.snd).card ≤ u+1 := by
  refine (card_le_card ?_).trans ((twice_budget h).2 0)
  intro t ht
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨i,hi⟩,j,hj⟩ := twice_integral S _ hp
  change a = (i:ℝ) at hi
  change b = (j:ℝ) at hj
  subst a
  subst b
  have mid := twice_down S i j hp 0 j (by simp) le_rfl
  rw [Int.cast_zero] at mid
  exact (mem_fiber _ _ _).mpr mid

/-- The two compressed source sets and an enlarged target determine a
single volume comparison. Only the target pays for the extra shifts. -/
private theorem compareAfterEnlargement (h : TileComparison)
    {A B C T : Finset Plane} {u v : ℕ}
    (a : budget A u v) (b : budget B u v) (c : budget C u v)
    (integral : Grid2.Integral T) (enlarge : Grid2.Enlarges (twice C) T)
    (size : T.card ≤ (twice C).card + 9 * ((v+1)+(u+1))) :
    ((hits A B C).card : ℝ) ≤
      comparison * (((A.card:ℝ)+B.card+C.card)/3 + (4*((u:ℝ)+v)+7))^2 := by
  have ia := twice_integral A
  have ib := twice_integral B
  have discrete : ((hits A B C).card:ℝ) ≤ (hits (twice A) (twice B) (twice C)).card :=
    Nat.cast_le.mpr (twice_hits A B C)
  have volumeBound := h (twice A) (twice B) T ia ib integral
  rw [Grid2.area_tiles ia,Grid2.area_tiles ib,Grid2.area_tiles integral] at volumeBound
  refine (discrete.trans (Grid2.count_le_volume ia ib enlarge)).trans (volumeBound.trans ?_)
  have pos : 0 ≤ comparison := by rw [capValue]; linarith [low]
  apply mul_le_mul_of_nonneg_left _ pos
  apply pow_le_pow_left₀ (by positivity)
  have bound (S : Finset Plane) (hs : budget S u v) :
      ((twice S).card:ℝ) ≤ S.card + (u:ℝ) + v + 1 := by
    exact_mod_cast twice_card hs
  have cost : (T.card:ℝ) ≤ (twice C).card + 9 * (((v:ℝ)+1)+(u+1)) := by
    exact_mod_cast size
  linarith only [bound A a,bound B b,bound C c,cost]

/-- Additive error before using a single common coarse constant. -/
theorem tileBound_tight (h : TileComparison)
    {A B C : Finset Plane} {u v : ℕ}
    (a : budget A u v) (b : budget B u v) (c : budget C u v) :
    ((hits A B C).card : ℝ) ≤
      comparison * (((A.card:ℝ)+B.card+C.card)/3 + (4*((u:ℝ)+v)+7))^2 := by
  obtain ⟨T,integral,enlarge,size⟩ :=
    boundary_tight (twice_integral C) (twice_down C) (twice_budget c).1 (twice_second c)
  exact compareAfterEnlargement h a b c integral enlarge size

/-- Ordered planar hits are controlled by the disk coefficient and a
linear allowance for the two projection bounds. -/
theorem tileBound (h : TileComparison) {A B C : Finset Plane} {u v : ℕ}
    (a : budget A u v) (b : budget B u v) (c : budget C u v) :
    ((hits A B C).card : ℝ) ≤
      comparison * (((A.card:ℝ)+B.card+C.card)/3 + 20*((u:ℝ)+v+1))^2 := by
  have pos : 0 ≤ comparison := by rw [capValue]; linarith [low]
  refine (tileBound_tight h a b c).trans (mul_le_mul_of_nonneg_left ?_ pos)
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Nat.cast_nonneg (α:=ℝ) u, Nat.cast_nonneg (α:=ℝ) v]

#print axioms tileBound_tight
#print axioms tileBound
end Equi
