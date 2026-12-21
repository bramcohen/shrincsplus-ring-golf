import Uniform2754IncompleteD1RankAmount
import Uniform2754IncompleteD1StartIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (startUnit firstMass)
set_option Elab.async false

def pairKey (k j : ℕ) :=
  let a := if j = k then 3 else 2
  if j = 1 then a else if j = 2 then 17*a else if j = 3 then 273*a else 0

def pairTerm (u q k j : ℕ) :=
  let paid := if k = 0 then 0 else if j = k then
    q.factorial * ceilDiv (startUnit q u k) (2^k) else firstMass q u k j
  paid * priceAmount 0 (16 * pairKey k j + 2) * 2^(28-j)

def pairTotal (u q k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pairTotal u q k n + pairTerm u q k n

def pairCost (u q k : ℕ) := ceilDiv (pairTotal u q k (k+1)) (2^76*q.factorial)

def pairAudit (u q data : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => pairAudit u q data k && Nat.beq (pairCost u q k)
      (_root_.Uniform2754.SideEval.Wide.digit 272 k data)

theorem pairAuditEq {u q data n : ℕ} (ok : pairAudit u q data n = true)
    (k : ℕ) (hk : k < n) :
    pairCost u q k = _root_.Uniform2754.SideEval.Wide.digit 272 k data := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pairAudit,Bool.and_eq_true,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

#print axioms pairAuditEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
