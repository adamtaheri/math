import Local
namespace Cert
theorem split_count (S o : Nat) :
    Disk.weight S (o+22) = Disk.weight S o + count S o := by
  suffices ∀ n, n ≤ 22 → Disk.weight S (o+n) = Disk.weight S o + Disk.weight (part S o) n from
    this 22 (by decide)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [Nat.add_succ,Disk.weight,Disk.weight.eq_2 (part S o),part_bit S o hn,ih (by omega),Nat.add_assoc]

theorem all_count (S : Nat) :
    Disk.weight S 267 = (S.testBit 0).toNat + (S.testBit 1).toNat + (S.testBit 2).toNat +
      (count S 3 + count S 25) + (count S 47 + count S 69) +
      (count S 91 + count S 113) + (count S 135 + count S 157) +
      (count S 179 + count S 201) + (count S 223 + count S 245) := by
  have w3 : Disk.weight S 3 = (S.testBit 0).toNat + (S.testBit 1).toNat + (S.testBit 2).toNat := by
    simp [Disk.weight]
  have f0 : Disk.weight S 25 = Disk.weight S 3 + count S 3 := split_count S 3
  have f1 : Disk.weight S 47 = Disk.weight S 25 + count S 25 := split_count S 25
  have f2 : Disk.weight S 69 = Disk.weight S 47 + count S 47 := split_count S 47
  have f3 : Disk.weight S 91 = Disk.weight S 69 + count S 69 := split_count S 69
  have f4 : Disk.weight S 113 = Disk.weight S 91 + count S 91 := split_count S 91
  have f5 : Disk.weight S 135 = Disk.weight S 113 + count S 113 := split_count S 113
  have f6 : Disk.weight S 157 = Disk.weight S 135 + count S 135 := split_count S 135
  have f7 : Disk.weight S 179 = Disk.weight S 157 + count S 157 := split_count S 157
  have f8 : Disk.weight S 201 = Disk.weight S 179 + count S 179 := split_count S 179
  have f9 : Disk.weight S 223 = Disk.weight S 201 + count S 201 := split_count S 201
  have f10 : Disk.weight S 245 = Disk.weight S 223 + count S 223 := split_count S 223
  have f11 : Disk.weight S 267 = Disk.weight S 245 + count S 245 := split_count S 245
  omega
end Cert
