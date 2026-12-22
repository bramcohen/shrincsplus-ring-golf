import Uniform2754IncompleteD1YoungStep
import Uniform2754IncompleteD1SevenStart

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem sevenEndEq {r : Row} (hl : r.last = 7) : sevenEnd r = youngEnd r := by
  funext s a
  rw [sevenEnd,youngEnd,terminalWeight,rankOracle,finalMasks,maskRateEq]
  simp only [hl]
  rfl

theorem sevenTailEq {r : Row} (hl : r.last = 7) (z : ℕ × ℕ) :
    YoungValue r z 28 346 (sevenTail r z) (sevenKernel r) := by
  rw [sevenKernel,sevenEndEq hl]
  have fin : YoungValue r z 32 82 (step rankPrice r r.last (payout z)) (youngEnd r) := by
    intro s flags _ size hi
    have start : r.start = 0 := by rw [Row.start,Row.block,hl]; decide
    exact youngEndEq r s (by rw [State.reset,if_neg (by omega)]) size hi flags z
  rw [hl] at fin
  have next := youngStepEq (k:=30) hl (Or.inr (rfl : 6 = 6)) (by decide) fin
  exact youngStepEq (k:=28) hl (Or.inl (rfl : 5 = 5)) (by decide) next

#print axioms sevenTailEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
