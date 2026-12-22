import Uniform2754IncompleteD1FifthFlow
import Uniform2754IncompleteD1FourthNumbers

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

def fifthRate (a j : ℕ) := priceAmount 1 (16 * (a * fourthKey j) + 2)

def fifthFinal (i j : ℕ) := 4 * fifthRate (if j = i then 3 else 2) j * 2^(28-j)

def fifthStay (i : ℕ) :=
  if i = 0 then 0 else fastBinomial i (fifthFinal i) * 2^(28-i+96)

def fifthWait (u q c i : ℕ) :=
  fifthFee u q c * (18 * fifthRate 2 i * 2^(28-i)) * 2^(28-i)

def fifthSum (u q c : ℕ) (f : ℕ → ℕ) :=
  let word := jumpPaidWord jumpTable u q c
  foldNat (fun i => mass q (jumpUnits q word) i * f i) (q+1)

def fifthTotalCost (u q c : ℕ) :=
  fifthSum u q c fifthStay +
    if 2 ≤ c then fifthSum u q (c-2) (fifthWait u q (c-2)) else 0

def fifthCost (u q c : ℕ) := ceilDiv (fifthTotalCost u q c) (2^202 * q.factorial)

def fifthAudit (u q data : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => fifthAudit u q data n && Nat.beq (fifthCost u q n) (digit 272 n data)

theorem fifthAuditStep {u q data n : ℕ} (ok : fifthAudit u q data n = true)
    (eq : Nat.beq (fifthCost u q n) (digit 272 n data) = true) :
    fifthAudit u q data (n+1) = true := by rw [fifthAudit,ok,eq]; rfl

theorem fifthEntry {u q data n : ℕ} (ok : fifthAudit u q data n = true)
    (c : ℕ) (hc : c < n) : fifthCost u q c = digit 272 c data := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fifthAudit,Bool.and_eq_true,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

#print axioms fifthEntry
#print axioms fifthAuditStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
