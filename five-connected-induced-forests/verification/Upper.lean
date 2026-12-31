import Blocks
import Sum
namespace Cert
theorem upper (S : Nat) (f : Forest S) : Disk.weight S 267 ≤ 133 := by
  obtain ⟨a,a'⟩ := side copy0 copy1 f
  obtain ⟨b,b'⟩ := side copy2 copy3 f
  obtain ⟨c,c'⟩ := side copy4 copy5 f
  have h : Disk.weight S 267 =
      (S.testBit 0).toNat + (S.testBit 1).toNat + (S.testBit 2).toNat +
      Total S 3 + Total S 47 + Total S 91 + Total S 135 + Total S 179 + Total S 223 :=
    all_count S
  cases h0 : S.testBit 0 <;> cases h1 : S.testBit 1 <;> cases h2 : S.testBit 2 <;>
    simp [Sel,h0,h1,h2] at a b c a' b' c' h <;> omega

theorem no_134 (S : Nat) (h : 134 ≤ Disk.weight S 267) : ¬ Forest S :=
  fun f => Nat.not_le_of_lt h (upper S f)

#print axioms upper
#print axioms no_134
end Cert
