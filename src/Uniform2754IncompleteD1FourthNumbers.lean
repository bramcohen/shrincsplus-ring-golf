import Uniform2754IncompleteD1JumpUnits
import Uniform2754IncompleteD1JumpTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
open _root_.Uniform2754.D1.Fresh (foldNat)
set_option Elab.async false
set_option exponentiation.threshold 4096

def fourthKey (i : ℕ) := if i = 1 then 1 else if i = 2 then 17 else if i = 3 then 273 else 0

def fourthRate (i : ℕ) := priceAmount 1 (16 * fourthKey i + 1)

def fourthLevel (k i : ℕ) := min k (if i = 0 then 0 else 1)

def fourthTerm (q k h word i : ℕ) :=
  if fourthLevel k i = h then mass q (jumpUnits q word) i * fourthRate i * 2^(28-i) else 0

def fourthTotal (u q k h : ℕ) :=
  foldNat (fourthTerm q k h (jumpPaidWord jumpTable u q k)) (q+1)

def fourthCost (u q k h : ℕ) :=
  ceilDiv (fourthTotal u q k h) (2^76 * q.factorial)

def fourthAudit (u q data : ℕ) : ℕ → Bool
  | 0 => true
  | a+1 => fourthAudit u q data a &&
    Nat.beq (fourthCost u q (a/2) (a%2)) (digit 272 a data)

theorem fourthStep {u q data a : ℕ} (prev : fourthAudit u q data a = true)
    (ok : Nat.beq (fourthCost u q (a/2) (a%2)) (digit 272 a data) = true) :
    fourthAudit u q data (a+1) = true := by rw [fourthAudit,prev,ok]; rfl

theorem fourthEntry {u q data n : ℕ} (ok : fourthAudit u q data n = true)
    (a : ℕ) (ha : a < n) :
    fourthCost u q (a/2) (a%2) = digit 272 a data := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fourthAudit,Bool.and_eq_true,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

def fourthCap (q data : ℕ) (z : ℕ × ℕ) :=
  if z.1 ≤ q ∧ z.2 ≤ 1 then digit 272 (2*z.1+z.2) data else 0

#print axioms fourthEntry
#print axioms fourthStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
