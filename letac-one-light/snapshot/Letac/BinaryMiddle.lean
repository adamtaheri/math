module
public import Letac.FirstReturn
public import Letac.Grid
import Letac.Reach

/-! Removing an intermediate progression from a second-translate window. -/
public section
noncomputable section
namespace Letac
open Finset Polynomial
namespace One

theorem spread_raw (D : One) (ds : List Digit) (q : ℤ)
    (hz : ∀ u ∈ ds, spread ds D.b (q-u.stride) = 0) :
    spread ds D.b q = D.b q := by
  induction ds with
  | nil => exact spread_nil _ _
  | cons u ds ih =>
    have pos (z : ℤ) : 0 ≤ spread ds D.b z := (D.bn z).trans (spread_le ds D.bn z)
    have part (z : ℤ) (k : ℕ) (hk : k < u.len) :
        spread ds D.b (z-(k:ℤ)*u.stride) ≤ spread (u::ds) D.b z := by
      rw [spread_cons,block]
      exact single_le_sum (f := fun k : ℕ => spread ds D.b (z-(k:ℤ)*u.stride))
        (fun _ _ => pos _) (mem_range.mpr hk)
    have he : spread ds D.b q = D.b q := by
      apply ih
      intro v hv
      have h := part (q-v.stride) 0 (by have := u.hlen; omega)
      simp only [Nat.cast_zero,zero_mul,sub_zero,hz v (List.mem_cons_of_mem _ hv)] at h
      exact le_antisymm h (pos _)
    rw [spread_cons,block,sum_eq_single_of_mem 0 (mem_range.mpr (by have := u.hlen; omega))]
    · simpa using he
    intro j hj hj'
    have h := part (q-u.stride) (j-1) (by have := mem_range.mp hj; omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,
      show q-u.stride-((j:ℤ)*u.stride-u.stride)=q-(j:ℤ)*u.stride by omega,
      hz u (by simp)] at h
    exact le_antisymm h (pos _)

end One
namespace Strip
open Letac.One
variable (S : Strip)

def Off (x u : ℤ) : Prop :=
  S.D.b (x-u) = 0 ∧ S.D.b (x-u-S.v) = 0 ∧ S.D.b (x+S.v+u) = 0 ∧
  S.D.b (x+u) = 0 ∧ S.D.b (x+S.v+u-S.N) = 0

private theorem blockrep {ds : List Digit} (hw : S.w = spread ds S.D.b)
    {u : Digit} (hu : u ∈ ds) :
    ∃ T : ℤ → ℝ, S.W = block u.stride u.len T ∧
      ∀ z, S.D.b z + S.D.b (z-S.r) ≤ T z := by
  classical
  let T := spread (S.d::ds.erase u) S.D.b
  have hperm : (S.d::ds).Perm (u::S.d::ds.erase u) :=
    (List.Perm.cons _ (List.perm_cons_erase hu)).trans (List.Perm.swap _ _ _)
  refine ⟨T,?_,?_⟩
  · funext n
    have h := spread_same (hperm.map Digit.poly).prod_eq S.D.b n
    rw [spread_cons,spread_cons u] at h
    rw [W,hw]
    exact h
  · intro z
    have h := block.two (r := S.r) (L := S.d.len) (k := 1) S.d.hlen (by decide)
      (fun n => (S.D.bn n).trans (spread_le (ds.erase u) S.D.bn n)) z
    simp only [Nat.cast_one,one_mul] at h
    unfold T
    rw [spread_cons]
    exact (add_le_add (spread_le _ S.D.bn _) (spread_le _ S.D.bn _)).trans h

private theorem blockkeep {u : Digit} {T : ℤ → ℝ} (h : S.W = block u.stride u.len T)
    (hT : ∀ z, S.D.b z + S.D.b (z-S.r) ≤ T z) (n : ℤ) :
    T n + T (n-u.stride) ≤ S.W n := by
  have hn (z : ℤ) : 0 ≤ T z := (add_nonneg (S.D.bn _) (S.D.bn _)).trans (hT z)
  simpa [h] using block.two (r := u.stride) (L := u.len) (k := 1)
    u.hlen (by decide) hn n

theorem filledOff {ds : List Digit} (hw : S.w = spread ds S.D.b)
    {x : ℤ} (hx : S.D.b x + S.D.b (x-S.r) = 1)
    {u : Digit} (hu : u ∈ ds) : S.Off x u.stride := by
  obtain ⟨T,h,hT⟩ := S.blockrep hw hu
  have hpos (z : ℤ) : S.D.b z ≤ T z :=
    (le_add_of_nonneg_right (S.D.bn _)).trans (hT z)
  have kk := S.blockkeep h hT
  have hx' := hT x
  rw [hx] at hx'
  have hk := kk (x+u.stride)
  rw [add_sub_cancel_right] at hk
  have hp := hpos (x+u.stride)
  have hq := S.D.bn (x+u.stride)
  have hn := S.bound (x+u.stride)
  have hf : S.W (x+u.stride) = 1 := by linarith only [hk,hx',hp,hq,hn]
  obtain ⟨-,hf₁,hf₂⟩ := S.neighbors hf
  rw [add_right_comm x] at hf₁ hf₂
  refine ⟨?_,?_,hf₁,by linarith only [hk,hx',hp,hq,hn],hf₂⟩
  · linarith only [kk x,hx',hpos (x-u.stride),S.bound x,S.D.bn (x-u.stride)]
  · rw [sub_right_comm x]
    linarith only [kk x,hx',hpos (x-u.stride),S.D.bn (x-u.stride),S.pair x,
      kk (x-S.v),hpos (x-S.v),S.D.bn (x-S.v),
      hpos (x-S.v-u.stride),S.D.bn (x-S.v-u.stride)]

/-- If the two shifted light samples are absent on either side and the
upper block is positive, a positive lower term at digit zero forces
the preceding lower block to be empty. -/
theorem middle_zero {ds : List Digit} (hw : S.w = spread ds S.D.b)
    {x : ℤ} {u : Digit} (hu : u ∈ ds) (hx : x+u.stride < S.N)
    (hoff : S.Off x u.stride) (hup : 0 < S.W (S.D.t+(x+S.v)))
    (hlo : 0 < S.D.b (S.D.t+x) + S.D.b (S.D.t+x-S.r)) :
    S.W (S.D.t+x-u.stride) = 0 := by
  obtain ⟨T,h,hT⟩ := S.blockrep hw hu
  have k := S.blockkeep h hT
  have hnn (z : ℤ) : 0 ≤ T z := (add_nonneg (S.D.bn _) (S.D.bn _)).trans (hT z)
  have hs := u.hstride
  have hv : 0 < S.v := S.e.hstride
  obtain ⟨f,g,a,b,c⟩ := hoff
  have hf := S.flux_binary (by omega : x+u.stride < S.N+S.v)
    (by rwa [add_right_comm]) b (by rwa [add_right_comm]) (S.D.neg _ (by omega))
  have hL := S.prev_binary (by omega : x-u.stride < S.N) f g
  rw [←add_sub_assoc] at hL
  apply hL.resolve_right
  intro he
  set z := S.D.t+(x+S.v)
  have hp := S.pair (z-u.stride)
  rw [show z-u.stride-S.v=S.D.t+x-u.stride by omega,he] at hp
  have hdiff := block.diff u.stride u.len T z
  rw [← h] at hdiff
  have hpos : 0 < T z := by
    linarith only [hdiff,hp,hup,hnn (z-(u.len:ℤ)*u.stride)]
  rw [show S.D.t+(x+u.stride+S.v)=z+u.stride by omega] at hf
  have ku := k (z+u.stride)
  rw [add_sub_cancel_right] at ku
  have one := hf.resolve_left (by linarith only [hpos,ku,hnn (z+u.stride)])
  have hpa := S.pair (z+u.stride)
  rw [one,show z+u.stride-S.v=S.D.t+x+u.stride by omega] at hpa
  have kl := k (S.D.t+x+u.stride)
  rw [add_sub_cancel_right] at kl
  linarith only [kl,hpa,hlo,hT (S.D.t+x),hnn (S.D.t+x+u.stride)]

theorem raw_at {ds : List Digit} (hw : S.w = spread ds S.D.b)
    {x : ℤ} (hm : ∀ u ∈ ds, x+u.stride < S.N)
    (hoff : ∀ u ∈ ds, S.Off x u.stride) (hup : 0 < S.W (S.D.t+(x+S.v)))
    (hlo : 0 < S.D.b (S.D.t+x) + S.D.b (S.D.t+x-S.r)) :
    S.w (S.D.t+x) = S.D.b (S.D.t+x) := by
  rw [hw]
  apply S.D.spread_raw
  intro u hu
  rw [← hw]
  exact le_antisymm ((S.wW _).trans (S.middle_zero hw hu (hm _ hu)
    (hoff _ hu) hup hlo).le) (S.wn _)

theorem gridOff (u : Digit) (ds : List Digit)
    (hu : S.D.r ≤ u.stride) (hv : u.stride < S.v)
    (hp : (∑ i ∈ range (S.D.p+1), (X : ℤ[X]) ^ (S.D.u i).toNat) =
      S.e.poly * (u.poly * (ds.map Digit.poly).prod)) :
    S.D.b (S.D.t-S.v) = 0 ∧ S.D.b (S.D.t+S.v) = 0 ∧
      S.D.b (S.D.t+S.v-S.N) = 0 ∧ S.D.b (S.D.t-u.stride) = 0 ∧
      S.D.b (S.D.t-u.stride-S.v) = 0 ∧
      (S.D.r < u.stride → S.Off S.D.t u.stride) := by
  have he := S.e.hlen
  have hl := u.hlen
  have hg := S.D.grid_member u S.e ds hp
  have h0 : ∃ i ≤ S.D.p, S.D.u i = 0 := ⟨0,Nat.zero_le _,S.D.u0⟩
  have h1 : ∃ i ≤ S.D.p, S.D.u i = u.stride := by
    simpa using hg 0 1 (by omega) hl
  have h2 : ∃ i ≤ S.D.p, S.D.u i = S.v := by
    simpa using hg 1 0 he (by omega)
  have h3 : ∃ i ≤ S.D.p, S.D.u i = S.v+u.stride := by simpa using hg 1 1 he hl
  have h4 : ∃ i ≤ S.D.p, S.D.u i = S.N-S.v := by
    simpa [N,Nat.cast_sub (by omega : 1 ≤ S.e.len),sub_mul] using
      hg (S.e.len-1) 0 (by omega) (by omega)
  have hvN : 2*S.v ≤ S.N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) S.e.hstride.le
  have ht := u.hstride
  have hx : S.D.b S.D.t = 1 ∨ S.D.t = S.D.t := Or.inr rfl
  have g1 := S.D.grid_sub hx h0 h1 ht
  have g2 := S.D.grid_sub hx h0 h3 (by omega)
  rw [add_zero] at g1 g2
  rw [show S.D.t-(S.v+u.stride)=S.D.t-u.stride-S.v by omega] at g2
  refine ⟨by simpa using S.D.grid_sub hx h0 h2 (by omega),
    S.D.grid_add hx h2 (by omega) (Or.inl (by omega)),?_,g1,g2,?_⟩
  · convert S.D.grid_sub hx h0 h4 (by omega) using 2; omega
  · intro hr
    refine ⟨g1,g2,?_,S.D.grid_add hx h1 ht (Or.inl hr),?_⟩
    · rw [add_assoc]
      exact S.D.grid_add hx h3 (by omega) (Or.inl (by omega))
    · convert S.D.grid_sub hx h1 h4 (by omega) using 2; omega

end Strip
end Letac
