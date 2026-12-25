import Uniform2753CountScreen
import Alias29ColumnFamilyBounds

/-! Built in isolation before landing. Checklist 1.2: moduli 124/56, layer sums, and the
"skip" rule located. Findings (scripts/skip_rule_check.py):
* digits 21/22/21/22, widths 54/43/54/43, HT3 first plain digit width 42 (one cut):
  `Uniform2753.CountScreen.layer` rows; NX (all words) matches `newNX` at 436/396/434/397
  for layers 0..3 (layer 3 with widths 42,43^21).
* The 2,753 rule is `Uniform2753.CountScreen.Row.Screened` (Uniform2753CountScreen.lean:62):
  `Valid ∧ Covers ∧ starts ≤ 2`, where `start d i = widths i - 1 - d i = 0` (digit at its OWN top
  value; the HT3 cut digit counts against 42). "Skip the two largest digit values" in SKELETON.md:21
  is a loose reading of `starts ≤ 2` (at most two digits at their top value), not a skip of two values.
* The signer's actual predicate is `skipOK` = `startsOf ≤ START_MAX(=2) ∧ FoldOK`
  (Alias29JointWord.lean:77; `skipOK_iff`). Differs at HT3 (cut digit: `htW l - 1 = 42`
  uniform) and in the fold (3-chain `FoldOK` vs 9-chain `Covers`); counts differ:
  script gives skipOK counts != newNS at 436/396/434/397.
Moduli 124/56 are table entries in docs/archive/Uniform2753Frozen.md:9-20; stated here. -/

set_option autoImplicit false

namespace Uniform2752.Draft
open Uniform2753.CountScreen

/-- Layer sums at 2,753 (as `Uniform2753Bridge.newV`): 436/396/434/397. -/
def sums2753 : ℕ → ℕ | 0 => 436 | 1 => 396 | 2 => 434 | _ => 397
/-- Sums on main for the 2,752 verify plan (VerifyPlan.candidate): 435/396/434/397. -/
def sums2752 : ℕ → ℕ | 0 => 435 | 1 => 396 | 2 => 434 | _ => 397

/-- Matching moduli table, HT0 root and HT3 fourth modulus (Frozen.md:20, row 124/56/cuts 1). -/
def ht0Root : ℕ := 124
def ht3Fourth : ℕ := 56
/-- Full matching-moduli lists, Frozen.md:9-12. -/
def moduli : ℕ → List ℕ
  | 0 => [124, 512, 256, 128, 64, 32, 16, 16]
  | 1 => [78, 512, 256, 128, 54, 32, 16, 16, 1]
  | 2 => [90, 512, 256, 128, 60, 32, 16, 8]
  | _ => [524288, 256, 128, 56, 32, 16, 16, 1]

theorem moduli_facts :
    (moduli 0).head? = some ht0Root ∧ (moduli 3).getD 3 0 = ht3Fourth ∧
    ht0Root = 124 ∧ ht3Fourth = 56 := by decide

/-- Digit counts, widths, cuts agree with the CountScreen rows. -/
theorem rows_match :
    (∀ l < 4, (layer l).target = sums2753 l) ∧
    (∀ l < 4, (layer l).plain + 9 = [21,22,21,22].getD l 0) ∧
    (∀ l < 4, (layer l).width = [54,43,54,43].getD l 0) ∧
    (layer 3).cuts = 1 ∧ (layer 0).cuts = 0 ∧ (layer 1).cuts = 0 ∧ (layer 2).cuts = 0 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> intro l hl <;> interval_cases l <;> rfl

/-- 436+396+434+397 = 1663 and 435+396+434+397 = 1662. -/
theorem sum_totals :
    ((List.range 4).map sums2753).sum = 1663 ∧ ((List.range 4).map sums2752).sum = 1662 := by
  decide

/-- Cuts reduce one digit width by one (`Row.front`): HT3 first plain digit has width 42. -/
theorem ht3_front : (layer 3).front ⟨0, by decide⟩ = 42 := by
  decide

/-- The 2,753 rule is the start count at most two (definition of `Screened`). -/
theorem screened_starts (l : ℕ) (hl : l < 4) (d : (layer l).Word) :
    (layer l).Screened d →
    (Finset.univ.filter fun i => (layer l).start d i = 0).card ≤ 2 :=
  fun h => ((screened_iff hl d).mp h).2.2

/-- The signer's `skipOK` count test (main) is the uniform-width start test; it equals the
CountScreen start test only when no cut digit reaches its own top (`cut_matters` is the witness
that they differ at HT3). -/
theorem skipOK_vs_screen : ∃ d : (layer 3).Word, (layer 3).Valid d ∧ (layer 3).Covers d ∧
    (Finset.univ.filter fun i => d i = 42).card ≤ 2 ∧ ¬ (layer 3).Screened d := cut_matters

#print axioms moduli_facts
#print axioms rows_match
#print axioms sum_totals
#print axioms screened_starts
#print axioms skipOK_vs_screen
end Uniform2752.Draft
