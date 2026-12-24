import Mate
namespace Neel
def marks (f : ℕ → Bool) : List (List ℕ) → ℕ
| [] => 0
| xs::ys => encode (xs.filter f) ||| marks f ys

theorem marksBit (f : ℕ → Bool) (ys : List (List ℕ)) (i : ℕ) :
    (marks f ys).testBit i = true ↔ i ∈ ys.flatten ∧ f i = true := by
  induction ys with
  | nil => simp [marks]
  | cons x xs ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,enc,List.mem_filter,ih,List.flatten_cons,List.mem_append]
    tauto

def GoodBins (ys : List (List ℕ)) :=
  marks (fun _ => true) ys = gaps ∧ marks keep ys = encode neelStarts
theorem exactList {ys : List (List ℕ)} (b : GoodBins ys) :
    ∀ p : ℕ, p + 6 ≤ 611953 → (neelPair p ↔ p ∈ neelStarts) := by
  intro p l
  rw [pair l,← b.1,← enc,← b.2,marksBit,marksBit]
  simp
end Neel
