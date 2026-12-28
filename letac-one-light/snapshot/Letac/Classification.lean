module
public import Letac.StageRuns
public import Letac.Compress
public import Letac.Fraction

/-!
Iterate the same obstruction at every spacing. The initial stage has
identical sequences in both terms. Subsequent stages need not.
-/
public section
noncomputable section
namespace Letac

theorem One.layers (D : One) (hor : D.u D.p ≤ 2*D.t) : Layers D.u D.p := by
  let E : Stage := {
    p := D.p, hp := D.hp, u := D.u, t := D.t, a := D.a, b := D.b, v := D.b
    u0 := D.u0
    inc := fun hi hk => lt_of_lt_of_le (lt_add_of_pos_right _ D.hr) (D.sep hi hk)
    symm := D.symm
    ht := D.hr.trans D.ht
    orient := hor, off := D.off, ha := D.ha, small := D.small
    b0 := D.b0, v0 := D.b0, bn := D.bn
    le := fun _ => le_rfl
    bound := D.bound, neg := D.neg
    binary := D.binary, vbinary := D.binary
    avoid := D.no_fraction
    no_reciprocal := D.no_reciprocal
    flat := D.flat }
  exact E.layers Stage.rigid

theorem Weak.layers (D : Weak) : Layers D.u D.p := by
  obtain ⟨E,hu,hp,-,-,hor⟩ := D.oriented
  have hl := E.layers hor
  rwa [hu,hp] at hl

theorem Flat.layers {A B : Die} (h : Flat A B) (S : Shape A) : Layers S.u S.p := by
  let D := S.toOne h
  change Layers D.u D.p
  rcases le_or_gt (D.u D.p) (2*D.t) with h0|h0
  · exact D.layers h0
  obtain ⟨E,hu,hp,_,ht,_⟩ := D.reverse_exists h0
  have ho : E.u E.p ≤ 2*E.t := by rw [hu,hp,ht]; omega
  have he := E.layers ho
  rwa [hu,hp] at he

theorem FinitePMF.Independent.layers {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}
    (h : P.Independent Q joint) (hu : FinitePMF.UniformOn (P.attainable Q) (P.sumProb Q joint))
    (S : Shape P.toDie) : Layers S.u S.p :=
  (h.uniformSum_iff_flat.mp hu).layers S

end Letac
