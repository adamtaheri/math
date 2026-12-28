module
public import Letac.Alternating
public import Letac.Windows
public import Letac.Rigidity
public import Letac.Endpoints

/-! From arbitrary shifted probability supports to the single-light problem.
Every coefficient equation is proved here from the flatness assumption.
The geometry of the unit labels is a hypothesis of the formal result. -/
@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- Relative coefficients, with missing positions set to zero. -/
def coeff (B : Die) (j : ℤ) : ℝ :=
  if B.base+j ∈ B.s then B.x (B.base+j) else 0

theorem Flat.array {A B : Die} (h : Flat A B) (n : ℤ) :
    (∑ i ∈ A.s, A.x i * coeff B (n-(i-A.base))) ∈ ({0,1} : Set ℝ) := by
  let N := A.base+B.base+n
  have he : (∑ t ∈ fiber A B N, A.x t.1*B.x t.2) ∈ ({0,1} : Set ℝ) := by
    by_cases hf : fiber A B N = ∅
    · simp [hf]
    obtain ⟨⟨i,j⟩,hij⟩ := ne_empty_iff_nonempty.mp hf
    obtain ⟨hi,hj,hs⟩ := (mem_fiber A B).mp hij
    rw [← hs, h.normalize i hi j hj]
    simp
  have hsum : (∑ i ∈ A.s, A.x i * coeff B (n-(i-A.base))) =
      ∑ t ∈ fiber A B N, A.x t.1*B.x t.2 := by
    rw [fiber, sum_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    let k := B.base+(n-(i-A.base))
    have ht (j : ℤ) : i+j=N ↔ j=k := by unfold N k; omega
    simp only [ht, sum_ite_eq', coeff, mul_ite, mul_zero, k]
  rw [hsum]
  exact he

/-- The geometric hypotheses for the one-light results. All u and t are
offsets from the least label. No condition here refers to the second die. -/
structure Shape (A : Die) where
  p : ℕ
  hp : 1 ≤ p
  u : ℕ → ℤ
  r : ℤ
  t : ℤ
  u0 : u 0 = 0
  u1 : u 1 = r
  hr : 0 < r
  step : ∀ i : ℕ, i < p → u i + r ≤ u (i+1)
  symm : ∀ i : ℕ, i ≤ p → u (p-i) = u p - u i
  ht : r < t
  lt_end : t < u p
  off : ∀ i : ℕ, i ≤ p → u i ≠ t
  support : A.s = insert (A.base+t) ((range (p+1)).image fun i => A.base+u i)
  units : ∀ i ≤ p, A.x (A.base+u i) = 1
  light : A.x (A.base+t) < 1

variable {A B : Die}

theorem Shape.inc (S : Shape A) {i k : ℕ} (hik : i < k) (hk : k ≤ S.p) :
    S.u i < S.u k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have := S.step k hk
    have := S.hr
    by_cases he : i = k
    · rw [he]; omega
    · have := ih (by omega) (by omega)
      omega

def Shape.toOne (S : Shape A) (h : Flat A B) : One where
  p := S.p
  hp := S.hp
  u := S.u
  r := S.r
  t := S.t
  a := A.x (A.base+S.t)
  b := coeff B
  u0 := S.u0
  u1 := S.u1
  hr := S.hr
  step := S.step
  symm := S.symm
  ht := S.ht
  lt_end := S.lt_end
  off := S.off
  ha := A.x_pos (by rw [S.support]; exact mem_insert_self _ _)
  small := S.light
  b0 := by simp [coeff,B.base_mem]
  bn := by intro j; unfold coeff; split <;> [exact (B.x_pos ‹_›).le; exact le_rfl]
  bound := by intro j; unfold coeff; split <;> [exact h.normalize.right_le ‹_›; exact zero_le_one]
  neg := by
    intro j hj
    exact ite_eq_right (fun hm => by have := B.le_label hm; omega)
  finite := by
    refine ⟨B.last-B.base,fun j hj => ?_⟩
    exact ite_eq_right (fun hm => by have := B.label_le hm; omega)
  flat := by
    intro n
    have hinj : Set.InjOn (fun i => A.base+S.u i) ↑(range (S.p+1)) := by
      intro i hi j hj hij
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      dsimp at hij
      rcases lt_trichotomy i j with hx | hx | hx
      · have := S.inc hx hj'; omega
      · exact hx
      · have := S.inc hx hi'; omega
    have hne : A.base+S.t ∉ (range (S.p+1)).image (fun i => A.base+S.u i) := by
      intro he
      obtain ⟨i,hi,heq⟩ := mem_image.mp he
      exact S.off i (Nat.le_of_lt_succ (mem_range.mp hi)) (add_left_cancel heq)
    have hc := h.array n
    rw [S.support, sum_insert hne, sum_image hinj, add_comm] at hc
    have hunit : (∑ i ∈ range (S.p+1), A.x (A.base+S.u i) *
        coeff B (n-(A.base+S.u i-A.base))) = ∑ i ∈ range (S.p+1), coeff B (n-S.u i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [S.units i (Nat.le_of_lt_succ (mem_range.mp hi)), one_mul, add_sub_cancel_left]
    rwa [hunit,add_sub_cancel_left] at hc

/-- A list allows the same gap to be used several times. -/
def Shape.Hits (S : Shape A) : Prop :=
  ∃ L : List ℕ, (∀ i ∈ L, i < S.p) ∧
    (L.map (fun i => S.u (i+1) - S.u i - S.r)).sum = 2*S.r

def Shape.Alternates (S : Shape A) : Prop :=
  (∀ i < S.p, S.u (i+1) = S.u i + S.r ↔ i % 2 = 0) ∧ S.p % 2 = 1

theorem One.list_excess (D : One) (L : List ℕ) (hs : ∀ i ∈ L, i < D.p) :
    D.Excess (L.map (fun i => D.u (i+1) - D.u i - D.r)).sum := by
  induction L with
  | nil => exact .zero
  | cons k l ih =>
    have hk := hs k List.mem_cons_self
    have hl := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have hs' := D.step k hk
    rw [List.map_cons, List.sum_cons, add_comm]
    by_cases he : D.u (k+1) - D.u k - D.r = 0
    · rwa [he, add_zero]
    · exact .step hl (by omega) hk (by omega)

theorem Flat.alternating (h : Flat A B) (S : Shape A) (hx : S.Hits) : S.Alternates := by
  obtain ⟨L,hL,he⟩ := hx
  have hs := (S.toOne h).list_excess L hL
  change (S.toOne h).Excess (L.map (fun i => S.u (i+1)-S.u i-S.r)).sum at hs
  rw [he] at hs
  exact (S.toOne h).alternating hs

theorem Flat.window_length (h : Flat A B) (S : Shape A) {i j : ℕ} (hend : i+j ≤ S.p)
    (hlt : ∀ k < j, S.u (i+k)-S.u i < S.u k+2*S.r) :
    S.u j ≤ S.u (i+j)-S.u i :=
  (S.toOne h).window_length hend hlt

theorem Flat.lexicographic (h : Flat A B) (S : Shape A) {i j : ℕ} (hend : i+(j+1) ≤ S.p)
    (heq : ∀ k < j, S.u (i+(k+1))-S.u (i+k) = S.u (k+1)-S.u k) :
    S.u (j+1)-S.u j ≤ S.u (i+(j+1))-S.u (i+j) :=
  (S.toOne h).lexicographic hend heq

theorem Flat.equal_runs (h : Flat A B) (S : Shape A) :
    ∃ L : ℕ, 2 ≤ L ∧ L ∣ S.p+1 ∧
      ∀ i < S.p, S.u (i+1) = S.u i + S.r ↔ ¬ L ∣ i+1 :=
  (S.toOne h).rigid

namespace FinitePMF
variable {P Q : FinitePMF} {joint : ℤ → ℤ → ℝ}

theorem Independent.alternating (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (S : Shape P.toDie) (hx : S.Hits) : S.Alternates :=
  (h.uniformSum_iff_flat.mp hu).alternating S hx

theorem Independent.window_length (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint))
    (S : Shape P.toDie) {i j : ℕ} (hend : i+j ≤ S.p)
    (hlt : ∀ k < j, S.u (i+k)-S.u i < S.u k+2*S.r) :
    S.u j ≤ S.u (i+j)-S.u i :=
  (h.uniformSum_iff_flat.mp hu).window_length S hend hlt

theorem Independent.equal_runs (h : Independent P Q joint)
    (hu : UniformOn (attainable P Q) (sumProb P Q joint)) (S : Shape P.toDie)
    :
    ∃ L : ℕ, 2 ≤ L ∧ L ∣ S.p+1 ∧
      ∀ i < S.p, S.u (i+1) = S.u i + S.r ↔ ¬ L ∣ i+1 :=
  (h.uniformSum_iff_flat.mp hu).equal_runs S

end FinitePMF
end Letac
