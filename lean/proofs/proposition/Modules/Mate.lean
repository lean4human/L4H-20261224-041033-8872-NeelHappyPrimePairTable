import Happy
import Gap
namespace Neel
def lit (x : ℕ) := good.testBit (score x)
def keep (x : ℕ) := lit x && lit (x+6)

theorem square (x : ℕ) : (x%10)^2 ≤ 81 :=
  Nat.pow_le_pow_left (by omega : x%10 ≤ 9) 2

theorem bound (x : ℕ) : score x ≤ 486 := by
  have := square x
  have h := square (x/10)
  have i := square (x/100)
  have j := square (x/1000)
  have k := square (x/10000)
  have m := square (x/100000)
  unfold score
  omega

theorem meaning {x : ℕ} (l : x < 1000000) :
    lit x = true ↔ neelHappy x ∧ Nat.Prime (neelStep x) := by
  rw [lit,orbit (bound x),next x,score_eq l]

theorem pair {p : ℕ} (l : p+6 ≤ 611953) :
    neelPair p ↔ gaps.testBit p = true ∧ keep p = true := by
  rw [gap l,keep,Bool.and_eq_true,meaning (by omega : p < 1000000),meaning (by omega : p+6 < 1000000)]
  unfold neelPair Gap
  tauto
end Neel
