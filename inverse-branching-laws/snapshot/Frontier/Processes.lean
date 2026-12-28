import Frontier.Infinite
import Frontier.MeasureReverse
import Frontier.Duality

/-! # Counting laws via conditioning on the infinite process -/

noncomputable section
namespace «GL»
open scoped Classical

namespace Law
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty I] [Nonempty J]

theorem count_iff_process (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1)
    (C : I → (I → ℕ) → ℝ) : L.CountConjugate C ↔ L.ProcessInverse C := by
  refine ⟨fun H => H.toProcess h, ?_⟩
  rintro ⟨hdiff,δ,p,μ,ν,rfl,hd,hp,hprob,hμ,hν,ha,hc⟩
  exact measure_to_count L δ p hd hp hprob hdiff μ ν hμ hν ha hc

def actualInverses (L : Law I J) (h : (Fintype.card J : ℝ) * (1 - L.b) < 1) :
    L.Inverses ≃ₜ {C // L.ProcessInverse C} :=
  (Homeomorph.refl _).subtype (L.count_iff_process h)

end Law

end «GL»
