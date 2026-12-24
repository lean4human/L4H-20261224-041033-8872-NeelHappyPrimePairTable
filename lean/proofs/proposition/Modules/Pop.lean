import Primes
namespace Neel
def pop : ℕ → ℕ → ℕ
| 0, x => x%2
| k+1, x => pop k (x % 2^(2^k)) + pop k (x >>> (2^k))

def tally : ℕ → ℕ → ℕ
| 0, _ => 0
| n+1, x => tally n x + (if x.testBit n then 1 else 0)

theorem equal {n x y : ℕ} (h : ∀ i < n, x.testBit i = y.testBit i) :
    tally n x = tally n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i l => h _ (by omega)),h _ (by omega)]

theorem plus (n m x : ℕ) : tally (n+m) x = tally n x + tally m (x >>> n) := by
  induction m with
  | zero => simp [tally]
  | succ m ih => rw [Nat.add_succ,tally,ih,tally.eq_2 (x >>> n) m,Nat.testBit_shiftRight,Nat.add_assoc]

theorem correct (k x : ℕ) : pop k x = tally (2^k) x := by
  induction k generalizing x with
  | zero =>
    change x % 2 = 0 + (if x.testBit 0 then 1 else 0)
    rw [Nat.testBit_zero]
    split <;> simp_all
  | succ k ih =>
    rw [pop,ih,ih,pow_succ,Nat.mul_two,plus]
    congr 1
    apply equal
    intro i l
    simp [Nat.testBit_mod_two_pow,l]

theorem prefixCount (n : ℕ) (l : n ≤ 611954) :
    ((List.range n).filter (fun i => decide i.Prime)).length = tally n primes := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih (by omega),tally]
    by_cases h : n.Prime <;> simp [h,List.filter,bit (by omega : n < 611954)]
end Neel
