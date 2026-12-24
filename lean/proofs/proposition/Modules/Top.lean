import Columns
namespace Neel
theorem pad (n m x : ℕ) :
    tally (n+m) (x % 2^n) = tally n x := by
  induction m with
  | zero =>
    apply equal
    intro i l
    simp [Nat.testBit_mod_two_pow,show i < n by omega]
  | succ m ih =>
    rw [Nat.add_succ,tally,ih,Nat.testBit_mod_two_pow]
    simp

theorem amount : ((List.range 611954).filter (fun i => decide i.Prime)).length = 50000 := by
  rw [prefixCount _ le_rfl,← pad 611954 14, show 611954+14 = 16*38248 by decide,← allBits 38248,← fast_eq (by decide : 38248 < 65535)]
  decide +kernel
end Neel
