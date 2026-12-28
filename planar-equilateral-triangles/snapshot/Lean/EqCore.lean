import Upper
import Mathlib.Analysis.Complex.Norm
open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace Equi
abbrev Pair := Sq.Pair

def u : ℂ := ⟨1/2,-Real.sqrt 3/2⟩
def v : ℂ := ⟨1/2,Real.sqrt 3/2⟩
lemma sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma uv : u+v=1 := by apply Complex.ext <;> simp [u,v] <;> ring
lemma prod : u*v=1 := by
  apply Complex.ext <;> simp [u,v] <;> nlinarith [sq]
lemma usq : u^2 = -v := by
  apply Complex.ext <;> simp [u,v,pow_two] <;> nlinarith [sq]
lemma vsq : v^2 = -u := by
  apply Complex.ext <;> simp [u,v,pow_two] <;> nlinarith [sq]
lemma une : u ≠ 0 := left_ne_zero_of_mul_eq_one prod
lemma vne : v ≠ 0 := right_ne_zero_of_mul_eq_one prod
lemma phase : -v ≠ 0 := neg_ne_zero.mpr vne
lemma notInv : (-v)^2 ≠ 1 := by
  rw [neg_sq,vsq]
  intro h
  have e := congrArg re h
  norm_num [u] at e

def mid (a c : ℂ) := u*a + v*c
def rot (p : Pair) : Pair := (mid p.1 p.2,p.1)
lemma cyclic (x y : ℂ) : mid (mid x y) x = y := by
  unfold mid
  linear_combination x*usq + y*prod
lemma r2 (p : Pair) : rot (rot p) = (p.2,(rot p).1) := Prod.ext (cyclic _ _) rfl
lemma r3 (p : Pair) : rot (rot (rot p)) = p := by rw [r2 (rot p),r2]; rfl

def counted (P : Finset ℂ) : Finset Pair :=
  (P ×ˢ P).filter (fun p => (rot p).1 ∈ P)
@[simp] lemma mem {p : Pair} {P : Finset ℂ} : p ∈ counted P ↔
    p.1 ∈ P ∧ p.2 ∈ P ∧ (rot p).1 ∈ P := by simp [counted,and_assoc]
lemma rotates {p : Pair} {P : Finset ℂ} (hp : p ∈ counted P) : rot p ∈ counted P := by
  obtain ⟨a,c,b⟩ := mem.mp hp
  rw [mem,r2]
  exact ⟨b,a,c⟩

def pick (L : Pair) (c : ℂ) : Pair :=
  (-v*L.1, u*L.2 + v*c - (-v)*L.1*conj (v*c))
lemma push {a : ℂ} {L : Pair} (ha : Sq.lies L a) (c : ℂ) :
    Sq.lies (pick L c) (mid a c) := by
  have cu : conj u = v := by apply Complex.ext <;> simp [u,v]; ring
  unfold Sq.lies at *
  simp only [pick,mid,map_add,map_mul,cu]
  linear_combination u*ha + L.1*conj a*vsq

lemma first_mid {a b c : ℂ} (h : mid a c = mid b c) : a=b :=
  mul_left_cancel₀ une (add_right_cancel h)

def follow (A : Finset ℂ) (f : ℂ → Pair) :=
  (A ×ˢ A).filter (fun p => (f p.2).1 = -v * (f p.1).1)
theorem half (A : Finset ℂ) (f : ℂ → Pair)
    (hn : ∀ a ∈ A, (f a).1 ≠ 0) : 2 * (follow A f).card ≤ A.card ^ 2 := by
  let F := follow A f
  have dis : Disjoint F (F.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have e : (f q.1).1 = -v * (f q.2).1 := (mem_filter.mp hp).2
    rw [(mem_filter.mp hq).2,← mul_assoc,← pow_two] at e
    exact notInv (mul_right_cancel₀ (hn _ (mem_product.mp (mem_filter.mp hq).1).1)
      (e.symm.trans (one_mul _).symm))
  have sub : F ∪ F.image Prod.swap ⊆ A ×ˢ A := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_product.mpr (mem_product.mp (mem_filter.mp hq).1).symm
  have b := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective,card_product] at b
  rw [two_mul,pow_two]
  exact b
end Equi
