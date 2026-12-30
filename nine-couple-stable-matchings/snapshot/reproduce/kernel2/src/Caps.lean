import Engine

/- Sufficient, local conditions for the score ceilings used by the two sweeps.
   Only rows through a selected representative history are queried.
   No legitimacy of the smaller-order tables is assumed in the row proof. -/
namespace MarriageChain.Nine.Caps
open MarriageUpper Trace Layer
noncomputable section

abbrev Size := Domain 9 → Nat
abbrev Signature := Domain 9 → Nat
abbrev Limit := Domain 9 → Signature → Nat

/-- Only a market on at most seven active men can invoke this hypothesis.
    Padded idle labels stay on the same board. A coarse index may be
    computed from the signature, subject to the same inequality. -/
def Small (s : Size) (F : Limit) : Prop :=
  ∀ D : Domain 9, Narrow D → ∀ L, straight empty L → (∀ A ∈ L, includes D A) →
    ∀ f, (∀ E, includes D E → f E = runCost s L E) →
      Layer.run L (fun _ => True) ≤ F D f

variable {W : Walk} {k : Nat} {s : Size} {F : Limit}

def dom (W : Walk) (i : Nat) (X : Mask) := read (last (moves W) i) X
def stored (W : Walk) (i : Nat) (X : Mask) := X = universeMask ∨ Narrow (dom W i X)
def costs (W : Walk) (s : Size) (i : Nat) := cost (moves W) (s ∘ moves W) i

theorem cap (sm : Small s F) (ok : Legal W k) {i : Nat} (time : i ≤ W.len)
    {X : Mask} (n : Narrow (dom W i X)) :
    values (moves W) i X ≤ F (dom W i X) (costs W s i) := by
  obtain ⟨a,b,c,d⟩ := Local.local_table ok time (dom W i X) s
  exact Nat.le_trans (Nat.le_of_eq c)
    (sm _ n _ a b _ (fun E h => (d E h).2))

/-- One needs the transfer test OR the local cap test. The latter is
allowed only at proper coordinates. Thus both clipping and maximizing over
other incoming rows are sound. Mark only the layer boundaries used here. -/
structure Rows (W : Walk) (s : Size) (F : Limit) where
  mark : Nat → Prop
  U : Nat → Mask → Nat
  initial : ∀ X, stored W 0 X → 1 ≤ U 0 X
  lastMarked : mark W.len
  prev : ∀ i, mark i → i ≠ 0 → ∃ t l, mark t ∧ 0 < l ∧ i = t + l ∧
    i ≤ W.len ∧ Separate (moves W) t l ∧ ∀ X, stored W i X →
      dot (U t) (incidenceRow (moves W) t l X) ≤ U i X ∨
      (Narrow (dom W i X) ∧ F (dom W i X) (costs W s i) ≤ U i X)

theorem dotLe {u v : Mask → Nat} (l : List Mask) (h : ∀ X ∈ l, u X ≤ v X) :
    dot u l ≤ dot v l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons X l ih =>
    exact Nat.add_le_add (h X (by simp)) (ih fun Y m => h Y (List.mem_cons_of_mem _ m))

theorem correct (sm : Small s F) (ok : Legal W k) (R : Rows W s F)
    (i : Nat) (mi : R.mark i) (X : Mask) (has : stored W i X) :
    values (moves W) i X ≤ R.U i X := by
  induction i using Nat.strongRecOn generalizing X with
  | ind i ih =>
    by_cases z : i = 0
    · subst i; exact R.initial X has
    obtain ⟨t,l,mt,pl,rfl,time,sep,step⟩ := R.prev i mi z
    rcases step X has with left | ⟨proper,right⟩
    · rw [walk_transfer ok time sep]
      refine Nat.le_trans (dotLe _ ?_) left
      intro Y mem
      apply ih t (by omega) mt Y
      rcases row_support sep (walk_two ok time) X has Y mem with h|h
      · exact .inl h.2
      exact .inr h
    exact Nat.le_trans (cap sm ok time proper) right

open Classical
def Rows.padded (R : Rows W s F) (i : Nat) (X : Mask) : Nat :=
  if R.mark i ∧ stored W i X then R.U i X else values (moves W) i X

theorem ceiling (sm : Small s F) (ok : Legal W k) (R : Rows W s F) :
    ∀ i X, values (moves W) i X ≤ R.padded i X := by
  intro i X
  unfold Rows.padded
  split
  · rename_i h
    exact correct sm ok R i h.1 X h.2
  exact Nat.le_refl _

theorem low (sm : Small s F) (ok : Legal W k) (R : Rows W s F)
    (last : R.U W.len universeMask ≤ 420) : score W ≤ 420 :=
  Nat.le_trans (correct sm ok R W.len R.lastMarked universeMask (.inl rfl)) last

#print axioms cap
#print axioms correct
#print axioms ceiling
#print axioms low
end
end MarriageChain.Nine.Caps
