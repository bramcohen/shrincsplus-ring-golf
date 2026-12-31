import RootDistinctShift
import RootDistinctMix
namespace Short2755.Primary.RootGame.Distinct
open Windows RateAudit Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section
def missing (t : Fin 3) : ℕ :=
 614407 + 512*82 + 512*(if t = 2 then N 1 - deep 1 else N 1)*2
theorem retained (t : Fin 3) (c : ℕ)
  (lo : npos t ≤ c + missing t) : 9991/10000*(npos t : ℚ) ≤ c := by
 have h : 9991/10000*(npos t : ℚ) ≤ (npos t : ℚ) - (missing t : ℚ) := by
  fin_cases t <;> decide +kernel
 have e : (npos t : ℚ) ≤ (c:ℚ) + (missing t : ℚ) := by exact_mod_cast lo
 linarith
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
def count (tier : J → Fin 3) (s : Finset J) (t : Fin 3) :=
 (s.filter (fun j => tier j = t)).card
def masked (tier : J → Fin 3) (s : K → Finset J) (f : Fin 3 → ℕ → ℚ)
    (k : K) (j : J) := if j ∈ s k then f (tier j) else (fun _ => 0)
theorem empty (p : ℚ) (n i : ℕ) : single p (fun _ => 0) n i = 0 := by
 induction n generalizing i with
 | zero => rfl
 | succ n ih => simp [single,ih]
omit [Fintype K] in
end
end Short2755.Primary.RootGame.Distinct
