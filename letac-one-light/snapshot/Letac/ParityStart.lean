module
public import Letac.Modular
import Letac.Early

/-! In the residue class of the light position, an earlier marker would
start another pulse. Its first return would have to occur by the light
position itself. -/
public section
noncomputable section
namespace Letac.Strip
open Finset

variable (S : Strip)

private theorem parity_negative {x : ℤ} (hx : x < 0) : S.F x = 0 ∨ S.F x = 1 := by
  have hb := S.cbin x
  unfold C at hb
  rw [S.D.neg _ hx,mul_zero,add_zero] at hb
  have hle : S.F x ≤ S.T x := by
    rw [← S.swap]
    exact block.first (by have := S.d.hlen; omega) S.Fn _
  by_cases h : ∀ k ∈ range S.e.len, S.w (S.D.t+x-(k:ℤ)*S.v) = 0
  · left; exact sum_eq_zero h
  push Not at h
  obtain ⟨k,hk,he⟩ := h
  have hh := (S.binary _ (show S.D.t+x-(k:ℤ)*S.v < S.D.t by
    have := mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ S.v from S.e.hstride.le)
    omega)).resolve_left he
  have ht : S.w (S.D.t+x-(k:ℤ)*S.v) ≤ S.F x :=
    single_le_sum (f := fun k : ℕ => S.w (S.D.t+x-(k:ℤ)*S.v)) (fun _ _ => S.wn _) hk
  right
  rcases hb with h|h <;> linarith only [hle,hh,ht,h]

private theorem first_parity (hr : S.r = 2) {y : ℤ} (hu : S.D.b y = 1)
    (hy : ∀ z : ℤ, z < y → 2 ∣ y-z → S.D.b z = 0) :
    S.F y = 1-S.D.a ∧ S.T y = 1-S.D.a := by
  have hstep {z : ℤ} (hb : ∀ j : ℕ, 1 ≤ j →
      S.F (z-(j:ℤ)*S.r) = 0 ∨ S.F (z-(j:ℤ)*S.r) = 1) :
      S.F z + S.D.a*S.D.b z = 0 ∨ S.F z + S.D.a*S.D.b z = 1 := by
    have hc := S.cbin z
    unfold C at hc
    rw [← S.swap] at hc
    have cut := cutBlock (k := 1) (L := S.d.len) (by have := S.d.hlen; omega)
      S.Fn (mul_nonneg S.D.ha.le (S.D.bn z)) hb hc
    simpa [block] using cut
  have hbin (k : ℕ) : ∀ z : ℤ, z < (k:ℤ) → z < y → 2 ∣ y-z →
      S.F z = 0 ∨ S.F z = 1 := by
    induction k with
    | zero => intro z hz _ _; exact S.parity_negative (by omega)
    | succ k ih =>
      intro z hz hzy hd
      have h := hstep (z := z) (fun j hj => by
        rw [hr]
        exact ih _ (by omega) (by omega) (by omega))
      simpa [hy z hzy hd] using h
  have h1 := hstep (z := y) (fun j hj => by
    rw [hr]
    exact hbin (y.toNat+1) _ (by omega) (by omega) (by omega))
  have h2 := S.cbin y
  unfold C at h2
  rw [hu,mul_one] at h1 h2
  constructor
  · rcases h1 with h|h <;> linarith only [h,S.Fn y,S.D.ha]
  · rcases h2 with h|h <;> linarith only [h,S.WT y,S.Wn (S.D.t+y),S.D.ha]

private theorem shifted_pulse (hl : 3 ≤ S.d.len) {y : ℤ}
    (hf : S.F y = 1-S.D.a) (ht : S.T y = 1-S.D.a)
    {k : ℕ} (hk : 0 < k)
    (hb : ∀ j : ℕ, 0 < j → j < k → S.D.b (y+(j:ℤ)*S.r) = 0) :
    let x := y+(k:ℤ)*S.r
    S.T x - S.F x = S.D.a ∨
    (S.T x - S.F x = 1-S.D.a ∧ 0 < S.F (x-S.r)) ∨ S.T x - S.F x = 1 := by
  let f (i : ℤ) := S.F (y+i)
  have he (i : ℤ) : block S.r S.d.len f i = S.T (y+i) := by
    rw [← S.swap]
    simp only [f,block,add_sub_assoc]
  have h1 := pulse (f := f) S.hr hl S.D.ha S.D.small (fun i => S.Fn _)
    (by simpa [f] using hf) (by rw [he,add_zero,ht]) hk (fun j hj hlt => by
      rw [he]
      have hc := S.cbin (y+(j:ℤ)*S.r)
      unfold C at hc
      simpa [hb j hj hlt] using hc)
  dsimp only at h1 ⊢
  rw [he] at h1
  simpa only [f,add_sub_assoc] using h1

/-- Every earlier partner coefficient of the same parity as the light
offset vanishes when the lower digit has stride two and length at least
three and the possible wrap from the upper digit is absent. -/
theorem parity_zero (hr : S.r = 2) (hl : 3 ≤ S.d.len) (ht : S.D.t < S.N)
    (hc : S.Clear S.D.t) (hclear : ∀ x : ℤ, S.D.b x = 1 → S.Clear x)
    (hwrap : S.D.b (S.D.t+2*S.r-S.N) = 0)
    {x : ℤ} (hx : 0 ≤ x) (hx' : x < S.D.t) (hp : 2 ∣ S.D.t-x) :
    S.D.b x = 0 := by
  classical
  by_contra hn
  have hfull := (S.D.binary hx').resolve_left hn
  have h : ∃ i : ℕ, S.D.b (i:ℤ) = 1 ∧ (i:ℤ) < S.D.t ∧ 2 ∣ S.D.t-(i:ℤ) :=
    ⟨x.toNat,by rw [Int.toNat_of_nonneg hx]; exact ⟨hfull,hx',hp⟩⟩
  let y := (Nat.find h : ℤ)
  obtain ⟨hy,hy',hp'⟩ := Nat.find_spec h
  change S.D.b y = 1 at hy
  change y < S.D.t at hy'
  change 2 ∣ S.D.t-y at hp'
  have hprev (z : ℤ) (hz : z < y) (hd : 2 ∣ y-z) : S.D.b z = 0 := by
    rcases lt_or_ge z 0 with hf|hf
    · exact S.D.neg z hf
    apply (S.D.binary (hz.trans hy')).resolve_right
    intro hb
    have hlo : Nat.find h ≤ z.toNat := Nat.find_min' h (by
      rw [Int.toNat_of_nonneg hf]; exact ⟨hb,by omega,by omega⟩)
    change z < (Nat.find h:ℤ) at hz
    omega
  obtain ⟨hf,hty⟩ := S.first_parity hr hy hprev
  have hv : 2*S.r < S.v := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ S.d.len by omega) S.hr.le) S.hv
  have hdiag : S.D.b S.D.t = 1-S.D.a := by
    simpa using S.D.translated_diag S.D.b0 (by have := S.D.hr; omega)
  have hz (k : ℕ) (hk : 0 < k) (hb : y+(k:ℤ)*S.r ≤ S.D.t) : S.D.b (y+(k:ℤ)*S.r) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hpulse := S.shifted_pulse hl hf hty hk (fun j hj hjk =>
        ih j hjk hj (by rw [hr] at hb ⊢; omega))
      dsimp only at hpulse
      rcases hb.eq_or_lt with he|he
      · rw [he] at hpulse
        exfalso
        apply S.no_return_tail hl hpulse ht hc (Or.inr hdiag) (Or.inr rfl)
          (fun h' => by exfalso; linarith only [hdiag,h',S.D.ha])
        intro hleft hup hu
        obtain ⟨h0,h1,h2⟩ := hc.2.2.2.2.2 (2*S.r) (.inl rfl)
        exact S.empty_flux (by omega) hleft hup h0 h1 h2 hwrap hu
      · apply (S.D.binary he).resolve_right
        intro h1
        have hc' := hclear _ h1
        have hbound : y+(k:ℤ)*S.r+S.r ≤ S.D.t := by
          rw [hr] at he ⊢
          omega
        apply S.no_return_tail hl hpulse (he.trans ht) hc' (Or.inl h1)
          (Or.inl rfl) (fun _ => rfl)
        intro hleft hup hu
        obtain ⟨ha,hb',hc''⟩ := hc'.2.2.2.2.2 S.r (.inr ⟨rfl,h1⟩)
        exact S.empty_flux (by omega) hleft hup ha hb' hc'' (S.D.neg _ (by omega)) hu
  obtain ⟨k,hk⟩ := hp'
  have he : y+(k.toNat:ℤ)*S.r = S.D.t := by rw [hr]; omega
  have hzero := hz k.toNat (by omega) he.le
  rw [he] at hzero
  linarith only [hzero,hdiag,S.D.small]

end Letac.Strip
