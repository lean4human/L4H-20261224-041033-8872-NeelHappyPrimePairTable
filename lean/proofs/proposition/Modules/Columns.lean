import Pop
namespace Neel
open Delta
def col (k x : ℕ) := x &&& stripes 16 k
def ones (x : ℕ) := if x.testBit 0 then 1 else 0

theorem low (k x : ℕ) : col (k+1) x = ones x + 65536 * col k (x >>> 16) := by
  have u : ones x < 2^16 := by unfold ones; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [col,successor _ _ (by decide),Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (by decide),
    Nat.add_comm,show (65536:ℕ) = 2^16 by rfl,Nat.testBit_two_pow_mul_add _ u]
  split
  · rename_i l
    by_cases e : i = 0
    · subst i
      by_cases a : x%2 = 1 <;> simp [ones,Nat.testBit_zero,a]
    have t : ones x < 2^i := lt_of_le_of_lt (by unfold ones; split <;> decide : ones x ≤ 1)
      (Nat.one_lt_two_pow e)
    rw [Nat.testBit_lt_two_pow t,show 1 = (2:ℕ)^0 by rfl,Nat.testBit_two_pow]
    simp [Ne.symm e]
  rename_i h
  rw [col,Nat.testBit_and,Nat.testBit_shiftRight,show 16+(i-16)=i by omega]

def slots : ℕ → ℕ → ℕ
| 0, _ => 0
| k+1, x => ones x + slots k (x >>> 16)

theorem sparse {k : ℕ} (h : k < 65535) (x : ℕ) :
    col k x % 65535 = slots k x ∧ slots k x ≤ k := by
  induction k generalizing x with
  | zero => simp [col,stripes,slots]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega) (x >>> 16)
    have c : ones x ≤ 1 := by unfold ones; split <;> decide
    rw [low,slots]
    constructor
    · rw [Nat.add_mod,Nat.mul_mod,a,Nat.mod_eq_of_lt (by omega : ones x < 65535),
        show 65536%65535 = 1 by rfl,Nat.one_mul,Nat.mod_eq_of_lt (by omega : slots k (x >>> 16) < 65535),
        Nat.mod_eq_of_lt (by omega)]
    omega

def across : ℕ → ℕ → ℕ → ℕ
| 0, _, _ => 0
| j+1, k, x => across j k x + slots k (x >>> j)

theorem cross (j k x : ℕ) : across j (k+1) x = tally j x + across j k (x >>> 16) := by
  induction j with
  | zero => simp [tally,across]
  | succ j ih =>
    rw [across,ih,slots,tally,across.eq_2 k (x >>> 16) j,ones,Nat.testBit_shiftRight,
      Nat.add_zero,← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm j 16]
    omega

theorem allBits (k x : ℕ) : across 16 k x = tally (16*k) x := by
  induction k generalizing x with
  | zero =>
    have z (j : ℕ) : across j 0 x = 0 := by induction j <;> simp_all [across,slots]
    simp [z,tally]
  | succ k ih =>
    rw [cross,ih,Nat.mul_succ,Nat.add_comm (16*k),plus]

def fast : ℕ → ℕ → ℕ → ℕ
| 0, _, _ => 0
| j+1, k, x => fast j k x + (col k (x >>> j)) % 65535

theorem fast_eq {k : ℕ} (l : k < 65535) (j x : ℕ) : fast j k x = across j k x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fast,across,ih,(sparse l _).1]
end Neel
