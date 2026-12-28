module
public import Letac.Extract
public import Letac.Translated

/-! Zeros forced by the selected grid at a full weight or the light offset. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial

variable (D : One)

theorem grid_sub {x y z : ℤ} (hx : D.b x = 1 ∨ x = D.t)
    (hy : ∃ i ≤ D.p, D.u i = y) (hz : ∃ j ≤ D.p, D.u j = z) (hlt : y < z) :
    D.b (x+y-z) = 0 := by
  obtain ⟨i,hi,rfl⟩ := hy
  obtain ⟨j,hj,rfl⟩ := hz
  have hij : i < j := by
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · rw [h] at hlt; omega
    · have := D.sep h hi
      have := D.hr
      omega
  rcases hx with h|rfl
  · exact D.unit_zero h hi hj hij.ne
  · simpa using D.translated_upper D.b0 (by have := D.hr; omega) hij hj

theorem grid_add {x z : ℤ} (hx : D.b x = 1 ∨ x = D.t)
    (hz : ∃ j ≤ D.p, D.u j = z) (hpos : 0 < z) (h : D.r < z ∨ D.b x = 1) :
    D.b (x+z) = 0 := by
  obtain ⟨j,hj,rfl⟩ := hz
  have hp : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; rw [D.u0] at hpos; omega)
  by_cases hb : D.b x = 1
  · simpa [D.u0] using D.unit_zero hb hj (Nat.zero_le _) hp.ne'
  have h1 := h.resolve_right hb
  have hn : j ≠ 0+1 := by rintro rfl; rw [D.u1] at h1; omega
  rw [hx.resolve_left hb]
  simpa [D.u0,hn] using D.translated D.b0 (by have := D.hr; omega) hj hp

/-- At a full partner weight the grid excludes all nonzero translated
differences. At the light offset, the positive shift by the lower stride
is omitted because it can join consecutive units. -/
theorem grid_zeros (d e : Digit) (ds : List Digit) (hsep : separated d e)
    (hl : 3 ≤ d.len)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod))
    {x : ℤ} (hx : D.b x = 1 ∨ x = D.t) :
    let v := e.stride
    let r := d.stride
    let N := (e.len:ℤ)*v
    D.b (x-v) = 0 ∧ D.b (x+v) = 0 ∧ D.b (x+v-N) = 0 ∧
      D.b (x-r) = 0 ∧ D.b (x-r-v) = 0 ∧
      ∀ u : ℤ, (u = 2*r ∨ (u = r ∧ D.b x = 1)) →
        D.b (x+v+u) = 0 ∧ D.b (x+u) = 0 ∧ D.b (x+v+u-N) = 0 := by
  dsimp only
  have hQ := e.hlen
  have hr := d.hstride
  have hv : 2*d.stride < e.stride := by
    have hl' := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ d.len by omega) hr.le
    exact hl'.trans_lt hsep
  have grid := D.grid_member d e ds hp
  have h0 : ∃ i ≤ D.p, D.u i = 0 := ⟨0,Nat.zero_le _,D.u0⟩
  have h1 : ∃ i ≤ D.p, D.u i = d.stride := by simpa using grid 0 1 (by omega) (by omega)
  have h2 : ∃ i ≤ D.p, D.u i = 2*d.stride := by simpa using grid 0 2 (by omega) (by omega)
  have h3 : ∃ i ≤ D.p, D.u i = e.stride := by simpa using grid 1 0 (by omega) (by omega)
  have h4 : ∃ i ≤ D.p, D.u i = e.stride+d.stride := by
    simpa using grid 1 1 (by omega) (by omega)
  have h5 : ∃ i ≤ D.p, D.u i = e.stride+2*d.stride := by
    simpa using grid 1 2 (by omega) (by omega)
  have h6 : ∃ i ≤ D.p, D.u i = (e.len:ℤ)*e.stride-e.stride := by
    simpa [Nat.cast_sub (show 1 ≤ e.len by omega),sub_mul] using grid (e.len-1) 0
      (by omega) (by omega)
  have he := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ e.len by omega) e.hstride.le
  have hmin : D.r ≤ d.stride := by
    obtain ⟨i,hi,hi'⟩ := h1
    rw [← hi']
    exact D.ub hi (Nat.pos_of_ne_zero (by rintro rfl; rw [D.u0] at hi'; omega))
  refine ⟨?_,D.grid_add hx h3 (by omega) (Or.inl (by omega)),?_,?_,?_,?_⟩
  · simpa using D.grid_sub hx h0 h3 (by omega)
  · rw [show x+e.stride-(e.len:ℤ)*e.stride =
      x+0-((e.len:ℤ)*e.stride-e.stride) by omega]
    exact D.grid_sub hx h0 h6 (by omega)
  · simpa using D.grid_sub hx h0 h1 hr
  · rw [show x-d.stride-e.stride = x+0-(e.stride+d.stride) by omega]
    exact D.grid_sub hx h0 h4 (by omega)
  · intro u hu
    have hu0 : 0 < u ∧ u ≤ 2*d.stride := by omega
    have hu1 : ∃ i ≤ D.p, D.u i = u := by
      rcases hu with rfl | ⟨rfl,-⟩
      · exact h2
      · exact h1
    have hu2 : ∃ i ≤ D.p, D.u i = e.stride+u := by
      rcases hu with rfl | ⟨rfl,-⟩
      · exact h5
      · exact h4
    refine ⟨?_,D.grid_add hx hu1 hu0.1 (hu.imp (fun h => by omega) And.right),?_⟩
    · rw [add_assoc]
      exact D.grid_add hx hu2 (by omega) (Or.inl (by omega))
    · rw [show x+e.stride+u-(e.len:ℤ)*e.stride =
        x+u-((e.len:ℤ)*e.stride-e.stride) by omega]
      exact D.grid_sub hx hu1 h6 (by omega)

end Letac.One
