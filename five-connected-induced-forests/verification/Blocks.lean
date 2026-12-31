import Local
namespace Cert
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
def TestPorts (o : Nat) (L : List Nat) : Bool :=
  (List.range 22).all fun i => !Disk.adj i 22 ||
    L.any fun y => decide (y < o) && Graph.adj (o+i) y
theorem read_ports {o : Nat} {L : List Nat} {P : SetN}
    (h : TestPorts o L = true) (sub : ∀ i ∈ L, P i) : Ports o P := by
  intro i li e
  have a := List.all_eq_true.mp h i (List.mem_range.mpr li)
  simp [e,List.any_eq_true] at a
  obtain ⟨y,hy,ly,ey⟩ := a
  exact ⟨y,ly,sub y hy,ey⟩

def Check (o x y : Nat) : Prop :=
  o+44 ≤ 267 ∧ x < o ∧ y < o ∧ x ≠ y ∧
  Fits o = true ∧ Fits (o+22) = true ∧
  TestPorts o [x,y] = true ∧ TestPorts (o+22) [x,y,o+6] = true ∧
  Graph.adj (o+1) x = true ∧ Graph.adj (o+1) y = true ∧
  Graph.adj (o+6) y = true ∧ Graph.adj (o+22+1) x = true ∧
  Graph.adj (o+22+1) (o+6) = true ∧ Graph.adj (o+22+6) y = true ∧
  Graph.adj (o+22+6) (o+6) = true

def Private (S o : Nat) : SetN := fun z => Sel S z ∧ o ≤ z ∧ z < o+44
def Total (S o : Nat) := count S o + count S (o+22)
theorem block {o x y S : Nat} (c : Check o x y) (f : Forest S) :
    Total S o ≤ 22 ∧ (Safe (Private S o) (Pair x y) → Total S o ≤ 21) := by
  obtain ⟨lo,lx,ly,ne,h1,h2,p1,p2,ax,ay,ry,bx,br,cy,cr⟩ := c
  have a := disk_bound f (by omega) h1
  have b := disk_bound f (by omega) h2
  unfold Total
  refine ⟨by omega,?_⟩
  intro s
  apply Nat.le_of_not_gt
  intro big
  have pt1 : Ports o (Pair x y) := read_ports p1 (by simp [Pair])
  have in1 : ∀ i, i < 22 → S.testBit (o+i) = true → Private S o (o+i) := by
    intro i li hi
    exact ⟨⟨by omega,hi⟩,by omega,by omega⟩
  rcases force s in1 h1 pt1 (by omega) with ha|hr
  · exact no_double s ha ⟨x,y,Or.inl rfl,Or.inr rfl,ne,ax,ay⟩
  have s' := protect s hr (Or.inr (Eq.refl y)) ry
  have pt2 : Ports (o+22) (Join (Pair x y) (fun z => z = o+6)) :=
    read_ports p2 (by simp [Join,Pair])
  have in2 : ∀ i, i < 22 → S.testBit (o+22+i) = true →
      Private S o (o+22+i) ∧ ¬ Pair x y (o+22+i) ∧ o+22+i ≠ o+6 := by
    intro i li hi
    exact ⟨⟨⟨by omega,hi⟩,by omega,by omega⟩,by unfold Pair; omega,by omega⟩
  rcases force s' in2 h2 pt2 (by omega) with hb|hc
  · exact no_double s' hb ⟨x,o+6,Or.inl (Or.inl rfl),Or.inr rfl,by omega,bx,br⟩
  · exact no_double s' hc ⟨y,o+6,Or.inl (Or.inr rfl),Or.inr rfl,by omega,cy,cr⟩

instance (o x y : Nat) : Decidable (Check o x y) := by unfold Check; infer_instance
theorem copy0 : Check 3 0 1 := by decide +kernel


theorem copy1 : Check 47 0 1 := by decide +kernel
theorem copy2 : Check 91 1 2 := by decide +kernel
theorem copy3 : Check 135 1 2 := by decide +kernel
theorem copy4 : Check 179 2 0 := by decide +kernel
theorem copy5 : Check 223 2 0 := by decide +kernel

theorem side {o x y S : Nat} (a : Check o x y) (b : Check (o+44) x y) (f : Forest S) :
    Total S o + Total S (o+44) ≤ 44 ∧
    (Sel S x → Sel S y → Total S o + Total S (o+44) ≤ 43) := by
  obtain ⟨ta,sa⟩ := block a f
  obtain ⟨tb,sb⟩ := block b f
  refine ⟨by omega,?_⟩
  intro hx hy
  have su : ∀ z, Private S o z → Sel S z := fun _ h => h.1
  have sv : ∀ z, Private S (o+44) z → Sel S z := fun _ h => h.1
  rcases safe_pair f hx hy su sv (fun z hz h => Nat.not_le.mpr hz.2.2 h.2.1) with q|q
  · have := sa q
    omega
  · have := sb q
    omega
end Cert
