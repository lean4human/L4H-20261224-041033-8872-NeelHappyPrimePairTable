import Sift
import Target
namespace Neel
open Delta

def primes :=
  let s := stripes 1 611954 ^^^ 3
  s &&& (s ^^^ crossed 781)

theorem bit {i : ℕ} (l : i < 611954) : primes.testBit i = true ↔ i.Prime := by
  by_cases a : i < 2
  · have t : (stripes 1 611954 ^^^ 3).testBit i = false := by
      rw [Nat.testBit_xor,(stripeBit (by decide : 0<1) (by omega : i < 1*611954)).mpr (one_dvd _)]
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl
    simp [primes,Nat.testBit_and,t,show ¬i.Prime from fun h => a.not_ge h.two_le]
  have w : (stripes 1 611954 ^^^ 3).testBit i = true := by
    rw [Nat.testBit_xor,(stripeBit (by decide : 0<1) (by omega : i < 1*611954)).mpr (one_dvd _)]
    have e : 3 < (2:ℕ)^i := lt_of_lt_of_le (by decide : 3 < (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow e]
    rfl
  rw [← sift (by omega : 2 ≤ i) (by unfold size;omega)]
  simp [primes,Nat.testBit_and,w,Nat.testBit_xor]
end Neel
