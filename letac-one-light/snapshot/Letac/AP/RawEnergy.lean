module
public import Letac.AP.Dual

/-!
Reversing a common family of shifts of an integer sequence H around M
preserves the first and second moments. The unreflected and reflected
expressions may be formed recursively as finite linear combinations.
-/
@[expose] public section
noncomputable section
namespace Letac.AP.Array
open Finset

private def agree (f g : ℤ → ℤ) :=
  ∃ S : Finset ℤ, ∀ T : Finset ℤ, S ⊆ T → (∑ n ∈ T, f n) = ∑ n ∈ T, g n

private inductive Reflected (H : ℤ → ℤ) (M : ℤ) : (ℤ → ℤ) → (ℤ → ℤ) → Prop where
  | atom (u v : ℤ) (hm : u + v = M) :
      Reflected H M (fun n => H (n-u)) (fun n => H (n-v))
  | linear (I : Finset ℕ) (a : ℕ → ℤ) (f g : ℕ → ℤ → ℤ)
      (h : ∀ i ∈ I, Reflected H M (f i) (g i)) :
      Reflected H M (fun n => ∑ i ∈ I, a i * f i n) (fun n => ∑ i ∈ I, a i * g i n)

private theorem linear_sum (I : Finset ℕ) (a : ℕ → ℤ) (f g : ℕ → ℤ → ℤ)
    (h : ∀ i ∈ I, agree (f i) (g i)) :
    agree (fun n => ∑ i ∈ I, a i * f i n) (fun n => ∑ i ∈ I, a i * g i n) := by
  unfold agree at *
  choose! S hS using h
  refine ⟨I.biUnion S, fun T hT => ?_⟩
  rw [sum_comm, sum_comm (s := T)]
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_sum,←mul_sum,hS i hi T (fun j hj => hT (mem_biUnion.mpr ⟨i,hi,hj⟩))]

variable {H : ℤ → ℤ} {M : ℤ} {L : Finset ℤ} {f g h k : ℤ → ℤ}

private theorem first (hL : ∀ n, H n ≠ 0 → n ∈ L) (hf : Reflected H M f g) :
    agree f g := by
  induction hf with
  | atom u v _ =>
    refine ⟨L.image (· + u) ∪ L.image (· + v), fun T hT => ?_⟩
    refine sum_bij_ne_zero (fun n _ _ => n-u+v) ?_ ?_ ?_ ?_
    · intro n _ hn
      exact hT (mem_union_right _ (mem_image_of_mem _ (hL _ hn)))
    · intro n _ _ m _ _ h; omega
    · intro n _ hn
      have hz : H (n-v+u-u) ≠ 0 := by simpa
      exact ⟨_,hT (mem_union_left _ (mem_image_of_mem _ (hL _ hn))),hz,by omega⟩
    · intro n _ _;simp
  | linear I a f g _ ih => exact linear_sum I a f g ih

private theorem cross (hL : ∀ n, H n ≠ 0 → n ∈ L) (hf : Reflected H M f g)
    (hh : Reflected H M h k) : agree (fun n => f n * h n) (fun n => g n * k n) := by
  induction hf with
  | atom u v hm =>
    induction hh with
    | atom x y hx =>
      refine ⟨L.image (· + u) ∪ L.image (· + y), fun T hT => ?_⟩
      refine sum_bij_ne_zero (fun n _ _ => n-u+y) ?_ ?_ ?_ ?_
      · intro n _ hn
        exact hT (mem_union_right _ (mem_image_of_mem _ (hL _ (left_ne_zero_of_mul hn))))
      · intro n _ _ m _ _ h; omega
      · intro n _ hn
        have hz : H (n-y+u-u) * H (n-y+u-x) ≠ 0 := by
          rw [show n-y+u-x=n-v by omega, add_sub_cancel_right, mul_comm]
          exact hn
        exact ⟨_,hT (mem_union_left _ (mem_image_of_mem _ (hL _ (right_ne_zero_of_mul hn)))),hz,by omega⟩
      · intro n _ _
        dsimp only
        rw [show n-u+y-v=n-x by omega,add_sub_cancel_right,mul_comm]
    | linear I a f g _ ih =>
      have he := linear_sum I a (fun i n => H (n-u) * f i n) (fun i n => H (n-v) * g i n) ih
      simpa only [mul_sum,mul_left_comm (H _)] using he
  | linear I a f g _ ih =>
    have he := linear_sum I a (fun i n => f i n * h n) (fun i n => g i n * k n) ih
    simpa only [sum_mul,mul_assoc] using he

private theorem refl_binary (hL : ∀ n, H n ≠ 0 → n ∈ L) (hf : Reflected H M f g)
    (hf' : ∀ n, f n = 0 ∨ f n = 1) (n : ℤ) : 0 ≤ g n ∧ g n ≤ 1 := by
  obtain ⟨S, hS⟩ := first hL hf
  obtain ⟨R, hR⟩ := cross hL hf hf
  let T := insert n (S ∪ R)
  have one := hS T (fun _ i => mem_insert_of_mem (mem_union_left _ i))
  have two := hR T (fun _ i => mem_insert_of_mem (mem_union_right _ i))
  have hz : ∑ k ∈ T, (g k*g k-g k) = 0 := by
    rw [sum_sub_distrib,←two,←one,←sum_sub_distrib]
    exact sum_eq_zero fun k _ => by rcases hf' k with h|h <;> simp [h]
  have nn (k : ℤ) (_ : k ∈ T) : 0 ≤ g k*g k-g k := by
    rw [←mul_sub_one]
    rcases le_or_gt (g k) 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have hx := (sum_eq_zero_iff_of_nonneg nn).mp hz n (mem_insert_self ..)
  rw [←mul_sub_one,mul_eq_zero] at hx
  omega

variable {W : Raw} {B : Basis W.a} (A : Array W B)

/-- At recursion depth i the two shifts add to i times the largest label.
Their extensions add one complementary pair of unit labels. -/
private theorem reflect_terms (i : ℕ) (hi : i ≤ B.d) (u v : ℤ)
    (hm : u + v = (i:ℤ) * W.u W.p) :
    Reflected (A.F B.d) (B.d * W.u W.p)
      (fun n => A.F i (n-u)) (fun n => A.G i (n-v)) := by
  induction hi using Nat.decreasingInduction generalizing u v with
  | self =>
    rw [A.g_end]
    exact Reflected.atom u v hm
  | of_succ i hi ih =>
    have he : (fun n => A.G i (n-v)) = fun n =>
        ∑ k ∈ range (W.p+1), A.G (i+1) (n-(v+W.flip (W.p-k))) := by
      funext n
      rw [←A.recursG i hi]
      refine sum_bij' (fun k _ => W.p-k) (fun k _ => W.p-k) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range]; omega
      · intro k hk; rw [mem_range]; omega
      · intro k hk; rw [mem_range] at hk; omega
      · intro k hk; rw [mem_range] at hk; omega
      · intro k hk
        rw [mem_range] at hk
        rw [show W.p-(W.p-k)=k by omega,sub_add_eq_sub_sub]
    have hf : (fun n => A.F i (n-u)) = fun n =>
        ∑ k ∈ range (W.p+1), A.F (i+1) (n-(u+W.u k)) := by
      funext n
      rw [←A.recurs i hi]
      simp only [sub_add_eq_sub_sub]
    rw [he,hf]
    have hl := Reflected.linear (H:=A.F B.d) (M:=B.d * W.u W.p)
      (range (W.p+1)) (fun _ => 1)
      (fun k n => A.F (i+1) (n-(u+W.u k)))
      (fun k n => A.G (i+1) (n-(v+W.flip (W.p-k)))) (by
        intro k hk
        apply ih
        rw [mem_range] at hk
        rw [Raw.flip,show W.p-(W.p-k)=k by omega]
        push_cast
        linarith)
    simpa only [one_mul] using hl

theorem rev_binary (n : ℤ) : 0 ≤ A.rev n ∧ A.rev n ≤ 1 := by
  have hr : Reflected (A.F B.d) (B.d * W.u W.p) (C W) A.rev := by
    rw [show C W = fun n => ∑ i ∈ range (B.d+1), B.e i * A.F i (n-i*W.t)
      from funext A.forward]
    exact Reflected.linear (range (B.d+1)) B.e
      (fun i n => A.F i (n-i*W.t)) (fun i n => A.G i (n-i*(W.u W.p-W.t)))
      (fun i hi => A.reflect_terms i (Nat.le_of_lt_succ (mem_range.mp hi)) _ _ (by ring))
  obtain ⟨N,hN⟩ := W.finite
  let L := (range (N.toNat+1)).image (fun j : ℕ => (j:ℤ))
  refine refl_binary (L:=L) ?_ hr (fun k => by unfold C;split <;> simp) n
  intro j hj
  have h0 := le_of_not_gt (fun h => hj (A.fneg _ le_rfl j h))
  have h1 : j ≤ N := by
    by_contra ht
    apply hj
    have hd := B.hd
    generalize hx : B.d = d at *
    cases d with
    | zero => omega
    | succ i =>
      rw [F]
      have hs : 0 ≤ (i:ℤ)*W.t := mul_nonneg (by omega) W.ht.le
      exact A.zero (hN _ (by omega)) i (by omega)
  exact mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩

end Letac.AP.Array
