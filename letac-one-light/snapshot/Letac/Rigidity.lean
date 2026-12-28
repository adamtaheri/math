module
public import Letac.RunRigidity
public import Letac.ShortRun

/-!
Equal run lengths for every light coefficient in (0,1). The orientation
condition used to locate the first short run is discharged by reversal.
-/
public section
noncomputable section
namespace Letac.One
variable (D : One)

theorem rigid_oriented (hor : D.u D.p ≤ 2*D.t) :
    ∃ L : ℕ, 2 ≤ L ∧ L ∣ D.p+1 ∧
      ∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ ¬ L ∣ i+1 := by
  classical
  have hex : ∃ i, i ≤ D.p ∧ D.cut i := ⟨D.p,le_rfl,.inl rfl⟩
  let n := Nat.find hex
  obtain ⟨hn,hc⟩ : n ≤ D.p ∧ D.cut n := Nat.find_spec hex
  have h0 : 0 < n := by
    by_contra hz
    rw [show n = 0 by omega] at hc
    rcases hc with he | he
    · have := D.hp
      omega
    · exact he (by simp [D.u1,D.u0])
  have h : ∀ j < n, D.u (j+1) = D.u j + D.r := by
    intro j hj
    by_contra he
    exact Nat.find_min hex hj ⟨by omega,.inr he⟩
  have hall : ∀ i ≤ D.p, D.cut i ↔ n+1 ∣ i+1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have prev : ∀ j < i, D.cut j ↔ n+1 ∣ j+1 := fun j hj => ih j hj (by omega)
      refine ⟨?_,D.no_long_lex hn hc h hi prev⟩
      intro he
      by_contra hd
      obtain ⟨ht,hpos⟩ := D.short_inputs hor hn h hi prev he hd
      exact D.no_premature hn hc h0 h hi prev he hd hor ht hpos
  refine ⟨n+1,by omega,(hall D.p le_rfl).mp (.inl rfl),?_⟩
  intro i hi
  rw [← hall i hi.le]
  simp [cut,hi.ne]

/-- Every maximal run at the smallest spacing has the same length. -/
theorem rigid :
    ∃ L : ℕ, 2 ≤ L ∧ L ∣ D.p+1 ∧
      ∀ i < D.p, D.u (i+1) = D.u i + D.r ↔ ¬ L ∣ i+1 := by
  rcases le_or_gt (D.u D.p) (2*D.t) with hor | hor
  · exact D.rigid_oriented hor
  obtain ⟨E,hu,hp,hr,ht,-⟩ := D.reverse_exists hor
  have ho : E.u E.p ≤ 2*E.t := by rw [hu,hp,ht]; omega
  have he := E.rigid_oriented ho
  rwa [hu,hp,hr] at he

end Letac.One
