import Primes
namespace Neel
def near (x : ℕ) := (x >>> 1) ||| (x >>> 2) ||| (x >>> 3) ||| (x >>> 4) ||| (x >>> 5)
def gaps := let t := primes &&& (primes >>> 6); t &&& (t ^^^ near primes)

def Gap (p : ℕ) := p.Prime ∧ (p+6).Prime ∧ ∀ t, p < t → t < p+6 → ¬Nat.Prime t
theorem clear (p : ℕ) : (∀ t, p < t → t < p+6 → ¬Nat.Prime t) ↔
    ¬(p+1).Prime ∧ ¬(p+2).Prime ∧ ¬(p+3).Prime ∧ ¬(p+4).Prime ∧ ¬(p+5).Prime := by
  constructor
  · intro h
    exact ⟨h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega),
      h _ (by omega) (by omega),h _ (by omega) (by omega)⟩
  intro h t a b
  rcases show t=p+1 ∨ t=p+2 ∨ t=p+3 ∨ t=p+4 ∨ t=p+5 by omega with rfl|rfl|rfl|rfl|rfl <;> tauto

theorem gap {p : ℕ} (l : p+6 ≤ 611953) : gaps.testBit p = true ↔ Gap p := by
  have a : ∀ i (_ : i ≤ 6), primes.testBit (i+p) = true ↔ Nat.Prime (p+i) := by
    intro i hi
    rw [bit (by omega),Nat.add_comm]
  simp only [gaps,near,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_xor,
    Gap,clear,← bit (by omega : p < 611954),← a 6 (by decide),← a 5 (by decide),
    ← a 4 (by decide),← a 3 (by decide),← a 2 (by decide),← a 1 (by decide)]
  generalize primes.testBit p = x
  generalize primes.testBit (6+p) = y
  cases x <;> cases y <;> simp [and_assoc]

def encode : List ℕ → ℕ
| [] => 0
| x::xs => 2^x ||| encode xs

theorem enc (xs : List ℕ) (i : ℕ) : (encode xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    grind
end Neel
