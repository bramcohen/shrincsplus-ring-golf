import HeavySiteBase2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

def correction (triple z : Bool) (n : ℕ) : ℚ :=
  if z then Guard.addition triple n else 0

def first (triple z : Bool) (n : ℕ) : ℚ :=
  if z then
    if 9 ≤ n ∧ n ≤ 19 then Guard.directCap triple n + Guard.interiorCap triple n else 0
  else if 10 ≤ n ∧ n ≤ 19 then
    if triple then tripleDirect n else direct n + 26 * Sieve.Columns.rho n
  else 0

theorem first_bound (triple z : Bool) (n : ℕ) :
    first triple z n + nearCap triple z n ≤
      (if 10 ≤ n ∧ n ≤ 19 then Frame.allowance triple n else 0) +
        correction triple z n := by
  by_cases band : 9 ≤ n ∧ n ≤ 19
  · cases z
    · by_cases h : 10 ≤ n
      · simp [first,nearCap,correction,h,band.2,Frame.allowance_eq triple n h band.2]
      have e : n = 9 := by omega
      subst n
      cases triple <;> decide +kernel
    have a := Guard.table triple n band.1 band.2
    by_cases h : 10 ≤ n
    · simp only [first,nearCap,correction,if_true,if_pos band,if_pos (And.intro h band.2)]
      rw [add_comm (Frame.exitUnit _ _)]
      exact a
    have e : n = 9 := by omega
    subst n
    cases triple <;> decide +kernel
  have no : ¬ (10 ≤ n ∧ n ≤ 19) := by omega
  have nine : n ≠ 9 := by omega
  have ten : n ≠ 10 := by omega
  cases triple <;> cases z <;>
    simp only [Bool.false_eq_true,if_false,if_true,first,nearCap,correction,Guard.addition,Guard.lateExtra,Frame.exitUnit,
      if_neg band,if_neg no,if_neg nine,if_neg ten] <;> split_ifs <;> norm_num <;> omega

theorem first_fee (table : I.direct = Frame.allowances I.triple) :
    first I.triple z (s-I.j) + nearCap I.triple z (s-I.j) ≤
      directFee I s + correction I.triple z (s-I.j) := by
  have eq : (I.j+10 ≤ s ∧ s ≤ I.j+19) ↔ (10 ≤ s-I.j ∧ s-I.j ≤ 19) := by omega
  simp only [directFee,table,eq]
  exact first_bound _ _ _
end Ledger

#print axioms Ledger.first_bound
#print axioms Ledger.first_fee
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
