import Orbit
namespace Neel
def good : ℕ := 1322434739747874466762704112656589343515108883198507863403847906613627942814299785965107365738986007745228876745448442306688

def audit (s : ℕ) : Bool :=
  if good.testBit s then decide (s.Prime ∧ neelStep^[16] s = 1)
  else decide (¬s.Prime) || (List.range 20).any (fun i => decide (neelStep^[i] s = 4))

def ok : ℕ → ℕ → Bool
| _, 0 => true
| a, n+1 => audit a && ok (a+1) n

theorem part {a n s : ℕ} (h : ok a n = true) (l : a ≤ s) (u : s < a+n) :
    audit s = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [ok,Bool.and_eq_true] at h
    rcases l.eq_or_lt with e|e
    · exact e ▸ h.1
    exact ih h.2 e (by omega)

theorem all (s : ℕ) (u : s ≤ 486) : audit s = true := by
  rcases lt_or_ge s 120 with h|h
  · exact part (a:=0) (n:=120) (by decide +kernel) (by omega) (by omega)
  rcases lt_or_ge s 240 with k|k
  · exact part (a:=120) (n:=120) (by decide +kernel) h (by omega)
  rcases lt_or_ge s 360 with j|j
  · exact part (a:=240) (n:=120) (by decide +kernel) k (by omega)
  exact part (a:=360) (n:=127) (by decide +kernel) j (by omega)

theorem orbit {s : ℕ} (l : s ≤ 486) :
    good.testBit s = true ↔ neelHappy s ∧ s.Prime := by
  have h := all s l
  unfold audit at h
  split at h
  · rename_i e
    obtain ⟨p,t⟩ := of_decide_eq_true h
    exact ⟨fun _ => ⟨⟨16,t⟩,p⟩,fun _ => e⟩
  rename_i e
  refine ⟨fun r => (e r).elim,?_⟩
  rintro ⟨t,p⟩
  rw [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨i,_,r⟩ := h.resolve_left (fun z => z p)
  have y := (jump i s).mp t
  rw [of_decide_eq_true r] at y
  exact (bad y).elim
end Neel
