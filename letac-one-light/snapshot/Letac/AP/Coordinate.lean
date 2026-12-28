module
public import Letac.AP.Basis

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset

namespace Basis
variable {a : ℝ} (B : Basis a)

def value (f : ℕ → ℤ) := ∑ i ∈ range B.d, f i * B.q i

def unit (k : ℕ) (i : ℕ) : ℤ := if i = k then 1 else 0

theorem single {k : ℕ} (hk : k < B.d) : B.value (unit k) = B.q k := by
  simp [value,unit,ite_mul,hk]

theorem unique {f g : ℕ → ℤ} (h : B.value f = B.value g) :
    ∀ i < B.d, f i = g i := by
  have hz : (∑ i ∈ range B.d, ((f i-g i : ℤ):ℝ)*B.q i) = 0 := by
    simp [sub_mul,sum_sub_distrib, show ∑ i ∈ range B.d, f i * B.q i =
      ∑ i ∈ range B.d, g i * B.q i from h]
  exact fun i hi => sub_eq_zero.mp (B.independent _ hz i hi)

def move (f : ℕ → ℤ) (i : ℕ) := if i=0 then 0 else f (i-1)
def coeff (f : ℕ → ℤ) : ℤ := ∑ i ∈ range B.d, B.e (i+1) * f i

theorem ahead (f : ℕ → ℤ) : a*B.value f = B.coeff f - B.value (move f) := by
  have h : (∑ i ∈ range B.d, (f i:ℝ) * B.q (i+1)) = B.value (move f) := by
    calc
      _ = ∑ i ∈ range (B.d+1), (move f i:ℝ) * B.q i := by
        rw [sum_range_succ']
        simp [move]
      _ = _ := by rw [sum_range_succ,B.qd,mul_zero,add_zero];rfl
  rw [←h,coeff,Int.cast_sum,value,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [B.step i (mem_range.mp hi)]
  push_cast
  ring

theorem numeric (z : ℤ) : B.value (fun i => z*unit 0 i) = z := by
  simp [value,unit,mul_ite,ite_mul,B.hd,B.q0]

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℤ) :
    B.value (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, B.value (f k) := by
  simp only [value,Int.cast_sum,sum_mul]
  rw [sum_comm]

theorem sub (f g : ℕ → ℤ) : B.value (fun i => f i-g i) = B.value f-B.value g := by
  simp [value,sub_mul,sum_sub_distrib]

end Basis
open Basis
variable (W : Raw) (B : Basis W.a)

def C (n : ℤ) : ℤ := if mass W n = 0 then 0 else 1

theorem Cval (n : ℤ) : ((C W n):ℝ) = mass W n := by
  rcases mbin W n with h|h <;> simp [C,h]

theorem coordinates (j : ℤ) : ∃ f, B.value f = W.b j := by
  suffices ∀ N : ℕ, ∀ k : ℤ, k < N → ∃ f, B.value f = W.b k from
    this (j.toNat+1) j (by omega)
  intro N
  induction N with
  | zero =>
    intro k hk
    exact ⟨fun _ => 0, by simp [value,W.neg _ (by omega : k < 0)]⟩
  | succ N ih =>
    intro k hk
    have ht := W.ht
    obtain ⟨f,hf⟩ := ih (k-W.t) (by omega)
    let s := (range (W.p+1)).erase 0
    have ex : ∀ i ∈ s, ∃ f, B.value f = W.b (k-W.u i) := by
      intro i hi
      obtain ⟨hi0,hi⟩ := mem_erase.mp hi
      have hh := W.inc (Nat.pos_of_ne_zero hi0) (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [W.u0] at hh
      exact ih _ (by omega)
    choose! g hg using ex
    let t (i : ℕ) := (∑ j ∈ s, g j i)
    have ht' : B.value t = ∑ j ∈ s, W.b (k-W.u j) :=
      (B.sum s g).trans (sum_congr rfl hg)
    let w (i : ℕ) := C W k * unit 0 i
    let z (i : ℕ) := B.coeff f * unit 0 i
    refine ⟨fun i => (w i-t i) - (z i-move f i),?_⟩
    rw [B.sub,B.sub w t,B.sub z (move f),show B.value w = mass W k by
      unfold w; rw [B.numeric,Cval],ht',show B.value z = B.coeff f from B.numeric _,←B.ahead,hf]
    have he := rem W k
    unfold s
    linarith

structure Array (W : Raw) (B : Basis W.a) where
  Y : ℤ → ℕ → ℤ
  repr : ∀ j, B.value (Y j) = W.b j

namespace Array
variable {W B} (A : Array W B)

theorem zero {j : ℤ} (h : W.b j = 0) : ∀ i < B.d, A.Y j i = 0 :=
  B.independent _ ((A.repr j).trans h)

theorem one {j : ℤ} (h : W.b j = 1) : ∀ i < B.d, A.Y j i = unit 0 i :=
  B.unique ((A.repr j).trans (by rw [h,B.single B.hd,B.q0]))

def V (n : ℤ) (i : ℕ) := ∑ k ∈ range (W.p+1), A.Y (n-W.u k) i

theorem terms (n : ℤ) : ∀ i < B.d, A.V n i =
    (C W n-B.coeff (A.Y (n-W.t)))*unit 0 i - (-1)*move (A.Y (n-W.t)) i := by
  let z := A.Y (n-W.t)
  let c := C W n-B.coeff z
  have huv : B.value (A.V n) = ∑ k ∈ range (W.p+1), W.b (n-W.u k) :=
    (B.sum _ (fun k => A.Y (n-W.u k))).trans (sum_congr rfl (fun _ _ => A.repr _))
  have hmove : B.value (fun i => (-1)*move z i) = -B.value (move z) := by
    simp [value,sum_neg_distrib]
  apply B.unique
  rw [huv,B.sub (fun i => c*unit 0 i) (fun i => (-1)*move z i),B.numeric,hmove]
  unfold c
  push_cast
  rw [Cval,mass]
  have hh := B.ahead z
  rw [show B.value z = W.b (n-W.t) from A.repr _] at hh
  linarith

theorem V0 (n : ℤ) : A.V n 0 = C W n-B.coeff (A.Y (n-W.t)) := by
  simpa [unit,move] using A.terms n 0 B.hd

theorem Vnext (n : ℤ) {i : ℕ} (hi : i+1 < B.d) : A.V n (i+1) = A.Y (n-W.t) i := by
  simpa [unit,move] using A.terms n (i+1) hi

def F : ℕ → ℤ → ℤ
  | 0,n => A.V n 0
  | i+1,n => A.Y (n+i*W.t) i

theorem recurs (i : ℕ) (hi : i < B.d) (n : ℤ) :
    ∑ k ∈ range (W.p+1), A.F (i+1) (n-W.u k) = A.F i n := by
  have h : (∑ k ∈ range (W.p+1), A.F (i+1) (n-W.u k)) = A.V (n+i*W.t) i := by
    unfold V
    refine sum_congr rfl fun k _ => ?_
    rw [F,sub_add_eq_add_sub]
  rw [h]
  cases i with
  | zero => simp [F]
  | succ i =>
    rw [A.Vnext _ hi,F, show n+↑(i+1)*W.t-W.t=n+i*W.t by push_cast;ring]

theorem forward (n : ℤ) : C W n = ∑ i ∈ range (B.d+1), B.e i * A.F i (n-i*W.t) := by
  rw [sum_range_succ',B.e0,Nat.cast_zero,zero_mul,sub_zero,one_mul,F,A.V0]
  have he : (∑ i ∈ range B.d, B.e (i+1)*A.F (i+1) (n-↑(i+1)*W.t)) =
      B.coeff (A.Y (n-W.t)) := by
    unfold Basis.coeff
    exact sum_congr rfl fun i _ => by
      rw [F,show n-↑(i+1)*W.t+i*W.t=n-W.t by push_cast;ring]
  rw [he];ring

end Array
end Letac.AP
