module
public import Letac.Modular
import Letac.Cross

/-! The first full cycle of a separated initial progression. -/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial

variable (D : One)

/-- A fractional term cannot use a positive shift if every such term
would sample a binary partner entry. -/
theorem spread_lt {ds : List Digit} {z : ℤ}
    (hh : ∀ d ∈ ds, z-d.stride < D.t)
    (hz : spread ds D.b z < 1) :
    spread ds D.b z = D.b z := by
  induction ds with
  | nil => rw [spread_nil]
  | cons d ds ih =>
    have he : spread (d::ds) D.b z = spread ds D.b z := by
      rw [spread_cons,block,sum_eq_single_of_mem 0
        (mem_range.mpr (by have := d.hlen; omega))]
      · simp
      intro k hk ne
      have hw := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) d.hstride.le
      have hh' := hh d (by simp)
      apply (D.spread_low ds _ (show z-(k:ℤ)*d.stride < D.t by omega)).resolve_right
      have hle := single_le_sum (f := fun i : ℕ => spread ds D.b (z-(i:ℤ)*d.stride))
        (fun _ _ => (D.bn _).trans (spread_le _ D.bn _)) hk
      rw [spread_cons,block] at hz
      exact not_le.mpr (hle.trans_lt hz)
    rw [he] at hz ⊢
    exact ih (fun r hr => hh r (List.mem_cons_of_mem _ hr)) hz

theorem later_strides {d : Digit} {ds : List Digit} (hc : (d::ds).IsChain separated) :
    ∀ e ∈ ds, (d.len:ℤ)*d.stride < e.stride := by
  induction ds generalizing d with
  | nil => simp
  | cons e ds ih =>
    obtain ⟨h,h'⟩ := List.isChain_cons_cons.mp hc
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h
    have hw := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ e.len by have := e.hlen; omega)
      e.hstride.le
    rw [one_mul] at hw
    exact lt_trans (show (d.len:ℤ)*d.stride < e.stride from h) (hw.trans_lt (ih h' _ hk))

/-- At the end of the first block of at least three labels, the partner
repeats its first fractional weight, preceded by a zero. -/
theorem first_cycle (d e : Digit) (ds : List Digit)
    (hc : (d::e::ds).IsChain separated) (hr : d.stride = D.r) (hl : 3 ≤ d.len)
    (ht : (d.len:ℤ)*D.r-D.r+e.stride ≤ 2*D.t)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) :
    D.b (D.t+(d.len:ℤ)*D.r) = 1-D.a ∧ D.b ((d.len:ℤ)*D.r) = 0 ∧
      D.b (D.t+((d.len:ℤ)-1)*D.r) = 0 := by
  have hpos := D.hr
  have hsep := (List.isChain_cons_cons.mp hc).1
  have hgrid : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      e.poly * (d.poly * (ds.map Digit.poly).prod) := by
    simp only [List.map_cons,List.prod_cons] at hp
    rw [hp,mul_left_comm]
  have he := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ e.len by exact_mod_cast e.hlen)
    e.hstride.le
  have hd := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ d.len by omega) D.hr.le
  have hm : (d.len:ℤ)*D.r < e.stride := by rw [←hr]; exact hsep
  have ht' : d.stride ≤ D.t := hr.le.trans D.ht.le
  obtain ⟨-,w,hmajor,hbin,hflat⟩ := D.extract_of_le d e ds hsep ht' hgrid
  let S : Strip := ⟨D,d,e,hsep,ht',w,hmajor,hbin,hflat⟩
  have clear₁ (j : ℕ) (hj : 0 < j) (hjl : j < d.len) : D.b ((j:ℤ)*d.stride) = 0 := by
    have hw := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ d.len by omega) D.hr.le
    rw [add_mul,one_mul] at hw
    exact D.no_early_multiple d e ds hsep hl hgrid j hj (by rw [hr]; omega) (by rw [hr]; omega)
  have hz0 : D.b ((d.len:ℤ)*D.r) = 0 := by
    by_contra hn
    have hu : D.b ((d.len:ℤ)*D.r) = 1 := by
      rcases lt_or_ge ((d.len:ℤ)*D.r) D.t with h|h
      · exact (D.binary h).resolve_left hn
      let z := (d.len:ℤ)*D.r-D.t
      have hz : D.b z = 0 := by
        apply (D.binary (by have := D.ht; unfold z; omega : z < D.t)).resolve_right
        intro hfull
        have hw : S.width = (d.len:ℤ)*D.r := by unfold Strip.width Strip.r; change (d.len:ℤ)*d.stride = _; rw [hr]
        have hv : S.v = e.stride := rfl
        have heq : z+(S.v-S.width) = S.v-D.t := by unfold z; omega
        have hbad : S.D.b (S.v-D.t) = 1 := by
          rw [← heq]
          apply S.propagate (x := z) hfull
          omega
        have hh := S.cbin (S.v-D.t)
        unfold Strip.C Strip.T at hh
        rw [hbad,mul_one,show S.D.t+(S.v-D.t) = S.v from add_sub_cancel _ _] at hh
        have hp := block.two (r := S.v) (L := S.e.len) (k := 1)
          S.e.hlen (by decide) S.Wn S.v
        rw [Nat.cast_one,one_mul,sub_self] at hp
        have h0 : 1 ≤ S.W 0 := S.D.b0 ▸ S.bW 0
        rcases hh with hh|hh <;> linarith only [hh,hp,S.Wn S.v,h0,S.D.ha]
      have hf := D.low_binary (by unfold z; omega : z < D.r) hz
      rw [show D.t+z=(d.len:ℤ)*D.r by unfold z; omega] at hf
      exact hf.resolve_left hn
    rw [←hr] at hu
    apply S.no_return hl (by omega : 0 < d.len) clear₁ _ _ (Or.inl hu)
    · change (d.len:ℤ)*d.stride+2*d.stride < (e.len:ℤ)*e.stride
      rw [hr]; omega
    · exact D.grid_zeros d e ds hsep hl hgrid (Or.inl hu)
  have clear (j : ℕ) (hj : 0 < j) (hjl : j ≤ d.len) : D.b ((j:ℤ)*D.r) = 0 := by
    rcases hjl.eq_or_lt with h|h
    · rwa [h]
    · rw [←hr]; exact clear₁ j hj h
  let F := spread (e::ds) D.b
  let T := block D.r d.len F
  have hF (n : ℤ) : 0 ≤ F n := (D.bn n).trans (spread_le _ D.bn n)
  have hFT := block.first (r:=D.r) (L:=d.len) (by omega) hF
  have hb (x : ℤ) : T (D.t+x) + D.a * D.b x = 0 ∨ T (D.t+x) + D.a * D.b x = 1 := by
    have h := D.flat (D.t+x)
    rw [← D.spread_eq _ hp, spread_cons,hr,add_sub_cancel_left] at h
    exact h
  have hb0 : D.b D.t = 1-D.a := by
    simpa using D.translated_diag D.b0 (by have := D.hr; omega)
  have hf : D.b D.t ≤ F D.t := spread_le _ D.bn _
  have ht0 : T D.t = 1-D.a := by
    have h := hb 0
    rw [add_zero,D.b0,mul_one] at h
    rcases h with h|h <;> linarith only [h,hFT D.t,hf,hb0]
  have hf0 : F D.t = 1-D.a := by linarith only [hf,hb0,hFT D.t,ht0]
  have hz1 : F (D.t-D.r) = 0 := by
    have h := block.two (r:=D.r) (L:=d.len) (k:=1) (by omega) (by decide) hF D.t
    rw [Nat.cast_one,one_mul] at h
    change F D.t + F (D.t-D.r) ≤ T D.t at h
    linarith only [h,hf0,ht0,hF (D.t-D.r)]
  have full (j : ℕ) (hj : 0 < j) (hjl : j < d.len) : T (D.t+(j:ℤ)*D.r) = 1 := by
    have h := block.two (r:=D.r) hjl hj hF (D.t+(j:ℤ)*D.r)
    rw [add_sub_cancel_right] at h
    have hb' := hb ((j:ℤ)*D.r)
    rw [clear _ hj hjl.le,mul_zero,add_zero] at hb'
    exact hb'.resolve_left (ne_of_gt (by
      unfold T; linarith only [h,hF (D.t+(j:ℤ)*D.r),hf0,D.small]))
  let x := (d.len:ℤ)*D.r
  have h1 : T (D.t+x-D.r) = 1 := by
    simpa only [Nat.cast_sub (show 1 ≤ d.len by omega),Nat.cast_one,sub_mul,one_mul,
      ← add_sub_assoc,x] using full (d.len-1) (by omega) (by omega)
  have h2 : T (D.t+x-D.r-D.r) = 1 := by
    have h := full (d.len-2) (by omega) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat,sub_mul] at h
    rwa [show D.t+x-D.r-D.r = D.t+((d.len:ℤ)*D.r-2*D.r) by unfold x; omega]
  have diff (n : ℤ) : T n - T (n-D.r) = F n - F (n-x) := block.diff _ _ _ _
  have hz : D.b x = 0 := clear _ (by omega) le_rfl
  have hend : F (D.t+x) = 1-D.a := by
    have h := hb x
    rw [hz,mul_zero,add_zero] at h
    have hd' := diff (D.t+x)
    rw [add_sub_cancel_right] at hd'
    rcases h with h|h <;> linarith only [h,h1,hd',hf0,D.ha,hF (D.t+x)]
  refine ⟨?_,hz,?_⟩
  · have hh (k : Digit) (hk : k ∈ e::ds) : D.t+x-k.stride < D.t := by
      have h := later_strides hc k hk
      rw [hr] at h
      unfold x; omega
    exact (D.spread_lt hh (hend.trans_lt (by linarith only [D.ha]))).symm.trans hend
  · have h := diff (D.t+x-D.r)
    rw [h1,h2,show D.t+x-D.r-x = D.t-D.r by omega,hz1] at h
    rw [sub_mul,one_mul,← add_sub_assoc]
    have hle : D.b (D.t+x-D.r) ≤ F (D.t+x-D.r) := spread_le _ D.bn _
    change D.b (D.t+x-D.r) = 0
    linarith only [h,hle,D.bn (D.t+x-D.r)]

end Letac.One
