import Mate
namespace Neel
theorem no : ¬ neelHappy 3307 := by
  intro h
  have t := (jump 7 3307).mp h
  rw [show neelStep^[7] 3307 = 4 by decide +kernel] at t
  exact bad t
theorem yes : neelHappy 3301 := ⟨16,by decide +kernel⟩
theorem excluded : ¬ neelPair 3301 := fun h => no h.2.2.2.2.1
theorem smallGap : Gap 3301 := (gap (by decide : 3301+6 ≤ 611953)).mp (by decide +kernel)
theorem between : ∀ t : ℕ, 3301 < t → t < 3307 → ¬ t.Prime := smallGap.2.2
end Neel
