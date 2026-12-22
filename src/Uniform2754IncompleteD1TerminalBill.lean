import Uniform2754IncompleteD1TerminalValue
import Uniform2754IncompleteD1RankOracle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def terminalUnits (r : Row) (s : State) :=
  terminalWeight r s * rankOracle r.last true (finalMasks r s) * 2^(28-s.center)

theorem terminalScale (i w v : ℕ) (hi : i ≤ 28) :
    (w : ℚ) * (v / 2^(i+2+48)) = (w : ℚ) * v * 2^(28-i) / 2^78 := by
  rw [show (78:ℕ) = (28-i)+(i+2+48) by omega,pow_add (2:ℚ) (28-i) (i+2+48),
    ←mul_div_assoc,mul_comm ((2:ℚ)^(28-i)),mul_div_mul_right _ _ (by positivity)]

theorem terminalStep (r : Row) (s source : State) (eq : source.reset r r.last = s)
    (size : s.marks.active.length ≤ s.center) (hi : s.center ≤ 28) (z : ℕ × ℕ) :
    step rankPrice r r.last (payout z) source =
      (terminalUnits r s : ℚ) / 2^78 * (if terminalClass s = z then 1 else 0) := by
  rw [lastDiagonal _ _ _ _ eq size,terminalPayout,←mul_assoc,terminalFactor,
    terminalScale _ _ _ hi,terminalUnits,rankOracleEq,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

#print axioms terminalStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
