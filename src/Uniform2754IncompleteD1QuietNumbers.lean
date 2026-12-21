import Uniform2754IncompleteD1QuietTail
import Uniform2754IncompleteD1StartIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (startUnit firstMass)
open _root_.Uniform2754.D1.Fresh (foldNat)
open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def quietPaid (u q k j : ℕ) := if k = 0 then 0 else if j = k then
  q.factorial * ceilDiv (startUnit q u k) (2^k) else firstMass q u k j

def quietTotalCost (u q d k : ℕ) :=
  foldNat (fun j => quietPaid u q k j * quietTail d 1 j (quietBit 0 k 0 j) 0 0) (k+1)

def quietCost (u q d k : ℕ) :=
  ceilDiv (quietTotalCost u q d k) (2^quietExponent d * q.factorial)

def quietAudit (u q d data : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => quietAudit u q d data k && Nat.beq (quietCost u q d k) (digit 272 k data)

theorem quietAuditEq {u q d data n : ℕ} (ok : quietAudit u q d data n = true)
    (k : ℕ) (hk : k < n) : quietCost u q d k = digit 272 k data := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [quietAudit,Bool.and_eq_true,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

#print axioms quietAuditEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
