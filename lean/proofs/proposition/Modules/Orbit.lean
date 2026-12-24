import Target
namespace Neel
theorem next (n : ℕ) : neelHappy n ↔ neelHappy (neelStep n) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',e]; decide +kernel⟩
  rintro ⟨k,e⟩
  exact ⟨k+1,e⟩

theorem stuck (n : ℕ) (e : neelStep^[8] n = n)
    (t : (List.range 8).all (fun k => decide (neelStep^[k] n ≠ 1)) = true) :
    ¬ neelHappy n := by
  rintro ⟨k,h⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases l : k < 8
    · exact of_decide_eq_true (List.all_eq_true.mp t k (List.mem_range.mpr l)) h
    apply ih (k-8) (by omega)
    rw [← Nat.sub_add_cancel (by omega : 8 ≤ k),Function.iterate_add_apply,e] at h
    exact h

theorem bad : ¬ neelHappy 4 := stuck 4 (by decide +kernel) (by decide +kernel)

theorem jump (k n : ℕ) : neelHappy n ↔ neelHappy (neelStep^[k] n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply',← next,← ih]

def score (s : ℕ) := ((s%10)^2 + (s/10%10)^2 + (s/100%10)^2 +
  (s/1000%10)^2 + (s/10000%10)^2 + (s/100000%10)^2)

theorem step (n : ℕ) : neelStep n = (n%10)^2 + neelStep (n/10) := by
  by_cases z : n=0
  · subst n; decide +kernel
  unfold neelStep
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (by omega : 0 < n),List.map_cons,List.sum_cons]

theorem score_eq {n : ℕ} (l : n < 1000000) : neelStep n = score n := by
  rw [step,step (n/10),step (n/10/10),step (n/10/10/10),step (n/10/10/10/10),
    step (n/10/10/10/10/10),show n/10/10/10/10/10/10 = 0 by omega,
    show neelStep 0 = 0 by decide +kernel]
  simp only [Nat.div_div_eq_div_mul,score,Nat.add_assoc,Nat.add_zero]
end Neel
