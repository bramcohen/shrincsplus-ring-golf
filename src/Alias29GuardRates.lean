import Alias29GuardNumbers
import Alias29ContactsCells
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset
set_option maxHeartbeats 1500000
open PhysicalRanks
noncomputable def cell (k r : ℕ) (sq : Bool) := if sq then secondCell k r else firstCell k r
theorem replace (k r : ℕ) (h : k < 4 ∧ r < 4) : firstCond k r = plain k r := by
 obtain ⟨a,b⟩ := h
 interval_cases k <;> interval_cases r
 · exact firstCond00
 · exact firstCond01
 · exact firstCond02
 · exact firstCond03
 · exact firstCond10
 · exact firstCond11
 · exact firstCond12
 · exact firstCond13
 · exact firstCond20
 · exact firstCond21
 · exact firstCond22
 · exact firstCond23
 · exact firstCond30
 · exact firstCond31
 · exact firstCond32
 · exact firstCond33
theorem simpleEq (k r : ℕ) (sq : Bool) : cell k r sq = simple k r sq := by
 unfold cell simple secondCell firstCell
 change _ = (if sq then (if k < 4 ∧ r < 4 then plain k r else 1) - deduction k r else (if k < 4 ∧ r < 4 then plain k r else 1))
 by_cases h : k < 4 ∧ r < 4
 · simp only [if_pos h,replace k r h]
 · simp only [if_neg h]
end Short2755.Primary.RootGame.Alias29.Saturate
