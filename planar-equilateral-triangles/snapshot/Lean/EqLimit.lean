import EqTop
open Finset Complex Filter
noncomputable section
namespace Equi

def coefficient : ℝ := 1/3 - Real.sqrt 3/(4*Real.pi)
lemma tripleCoefficient : beta = 3*coefficient := by
  unfold beta coefficient
  ring

def values (n : ℕ) : Set ℝ :=
  {x | ∃ P : Finset ℂ, P.card = n ∧ ((triangles P).card:ℝ) = x}
def maximum (n : ℕ) : ℝ := sSup (values n)

-- A geometric construction providing only the lower estimate.
def DiskLower : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ P : Finset ℂ, P.card = n ∧ (coefficient - e)*n^2 ≤ ((triangles P).card:ℝ)

theorem equilateralUpper (shao : ShaoLine) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((triangles P).card:ℝ) ≤ (coefficient + e)*P.card^2 := by
  obtain ⟨N,hN⟩ := upper shao (3*e) (by positivity)
  refine ⟨N,fun P hn => ?_⟩
  have h := hN P hn
  rw [tripleCoefficient] at h
  have g : 3*((triangles P).card:ℝ) ≤ (counted P).card := by
    exact_mod_cast unorderedBound P
  linarith

theorem equilateralLimit (shao : ShaoLine) (disk : DiskLower) :
    Tendsto (fun n : ℕ => maximum n / n^2) atTop
      (nhds (1/3 - Real.sqrt 3/(4*Real.pi))) := by
  change Tendsto _ _ (nhds coefficient)
  have estimate (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop, coefficient - e ≤ maximum n / n^2 ∧
        maximum n / n^2 ≤ coefficient + e := by
    obtain ⟨k,hk⟩ := equilateralUpper shao e he
    obtain ⟨l,hl⟩ := disk e he
    refine (eventually_ge_atTop (k+l+1)).mono ?_
    intro n hn
    have hpos : 0 < (n:ℝ)^2 := by
      have h : 0 < n := by omega
      positivity
    obtain ⟨P,hP,hh⟩ := hl n (by omega)
    have hp : ((triangles P).card:ℝ) ∈ values n := ⟨P,hP,rfl⟩
    have hb : ∀ x ∈ values n, x ≤ (coefficient + e)*n^2 := by
      rintro x ⟨Q,hQ,rfl⟩
      simpa only [hQ] using hk Q (by omega)
    exact ⟨(le_div_iff₀ hpos).mpr (hh.trans (le_csSup ⟨_,hb⟩ hp)),
      (div_le_iff₀ hpos).mpr (csSup_le ⟨_,hp⟩ hb)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (estimate ((coefficient-a)/2) (by linarith)).mono (fun _ h => by linarith [h.1])
  · intro b hb
    exact (estimate ((b-coefficient)/2) (by linarith)).mono (fun _ h => by linarith [h.2])
end Equi
