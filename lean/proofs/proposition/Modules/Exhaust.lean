import Table
namespace Neel
theorem exhaustive : marks (fun _ => true) bins = gaps := by decide +kernel
theorem answer : ∀ p : ℕ, p + 6 ≤ 611953 → (neelPair p ↔ p ∈ neelStarts) := exactList (ys:=bins) ⟨exhaustive,accepted⟩
end Neel
