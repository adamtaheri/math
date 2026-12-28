module
public import Letac.Extract
public import Letac.Cross
import Letac.Orient
import Letac.Early

/-!
Reachable offsets starting from zero may mix steps from different digit
pairs. Each step uses only the cutoff of its own lower digit.
-/
public section
noncomputable section
namespace Letac
open Finset Polynomial

/-- Each step adds the distance between the next stride and the width
of the selected lower digit. The two digits need not be consecutive. -/
inductive Reach (ds : List Digit) : ℤ → Prop where
  | zero : Reach ds 0
  | step {d e : Digit} {x : ℤ} :
      d ∈ ds → e ∈ ds → separated d e → Reach ds x →
      x + (e.stride - (d.len:ℤ)*d.stride) < (d.len:ℤ)*d.stride →
      Reach ds (x + (e.stride - (d.len:ℤ)*d.stride))

theorem split_digits {d e : Digit} {ds : List Digit}
    (hd : d ∈ ds) (he : e ∈ ds) (hsep : separated d e) :
    ∃ rest : List Digit, (ds.map Digit.poly).prod =
      e.poly * (d.poly * (rest.map Digit.poly).prod) := by
  classical
  have hne : d ≠ e := by
    rintro rfl
    unfold separated at hsep
    have h := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ d.len by have := d.hlen; omega) d.hstride.le
    rw [one_mul] at h
    exact hsep.not_ge h
  have p := List.perm_cons_erase he
  have q := List.perm_cons_erase ((List.mem_cons.mp (p.mem_iff.mp hd)).resolve_left hne)
  refine ⟨(ds.erase e).erase d,?_⟩
  rw [(p.map Digit.poly).prod_eq, List.map_cons, List.prod_cons,
    (q.map Digit.poly).prod_eq, List.map_cons, List.prod_cons]

/-- Every reachable offset has weight one for the same oriented partner. -/
theorem One.reach_full (D : One) (ht : D.u D.p ≤ 2*D.t) {ds : List Digit}
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) = (ds.map Digit.poly).prod)
    {x : ℤ} (hx : Reach ds x) : D.b x = 1 := by
  induction hx with
  | zero => exact D.b0
  | @step d e x hd he hsep _ hy ih =>
    obtain ⟨rest, hr⟩ := split_digits hd he hsep
    obtain ⟨hs,w,hw,hbin,hflat⟩ := D.extract d e rest hsep ht (hp.trans hr)
    let S : Strip := ⟨D,d,e,hsep,hs,w,hw,hbin,hflat⟩
    exact S.propagate ih hy

/-- The orientation and unit polynomial used for every extracted pair. -/
theorem Flat.oriented_digits {A B : Die} (h : Flat A B) (hl : A.oneLight)
    {ds : List Digit} (hp : A.indicator = (ds.map Digit.poly).prod) :
    ∃ D : One, D.u D.p ≤ 2*D.t ∧
      (∑ k ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u k).toNat) = (ds.map Digit.poly).prod ∧
      A.maxima = (range (D.p+1)).image (fun i => A.base + D.u i) := by
  obtain ⟨W,-,hu⟩ := h.maximal_model hl
  obtain ⟨D,hd,hp',-,-,ht⟩ := W.oriented
  have hinj : Set.InjOn (fun k => A.base + W.u k) ↑(range (W.p+1)) := by
    intro k hk l hl' heq
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hl'' := Nat.le_of_lt_succ (mem_range.mp hl')
    dsimp at heq
    rcases lt_trichotomy k l with hkl|hkl|hkl
    · have := W.inc hkl hl''; omega
    · exact hkl
    · have := W.inc hkl hk'; omega
  have hpoly : (∑ k ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u k).toNat) =
      (ds.map Digit.poly).prod := by
    rw [← hp, Die.indicator, hu, sum_image hinj, hd, hp']
    simp only [add_sub_cancel_left]
  exact ⟨D,ht,hpoly,by rw [hd,hp',hu]⟩

/-- Distinct reachable offsets give disjoint translates of the maxima.
The factorization can be presented in any order. -/
theorem Flat.disjoint_reachable {A B : Die} (h : Flat A B) (hl : A.oneLight)
    {ds : List Digit} (hp : A.indicator = (ds.map Digit.poly).prod)
    {x y : ℤ} (hx : Reach ds x) (hy : Reach ds y) (hne : x ≠ y)
    {i j : ℤ} (hi : i ∈ A.maxima) (hj : j ∈ A.maxima) : i+x ≠ j+y := by
  obtain ⟨D,ht,hpoly,hu⟩ := h.oriented_digits hl hp
  have hx' := D.reach_full ht hpoly hx
  have hy' := D.reach_full ht hpoly hy
  rw [hu] at hi hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hj
  intro heq
  have hkl : k ≠ l := by rintro rfl; omega
  have hz := D.unit_zero hx' (Nat.le_of_lt_succ (mem_range.mp hk))
    (Nat.le_of_lt_succ (mem_range.mp hl')) hkl
  rw [show x + D.u k - D.u l = y by omega, hy'] at hz
  exact one_ne_zero hz

/-- Uniformity on the attainable sums forces the reachable translates
of the maximum-probability labels to be pairwise disjoint. -/
theorem FinitePMF.Independent.disjoint_reachable {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}
    (h : P.Independent Q joint)
    (hu : FinitePMF.UniformOn (FinitePMF.attainable P Q) (FinitePMF.sumProb P Q joint))
    (hl : P.toDie.oneLight)
    {ds : List Digit} (hp : P.toDie.indicator = (ds.map Digit.poly).prod)
    {x y : ℤ} (hx : Reach ds x) (hy : Reach ds y) (hne : x ≠ y)
    {i j : ℤ} (hi : i ∈ P.toDie.maxima) (hj : j ∈ P.toDie.maxima) : i+x ≠ j+y :=
  Flat.disjoint_reachable (h.uniformSum_iff_flat.mp hu) hl hp hx hy hne hi hj

end Letac
