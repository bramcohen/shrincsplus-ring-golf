import Uniform2754IncompletePrefixRateScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {x : Ticket} {i : ℕ}

theorem rateTier (z : Stopped.Term k q i x) (a : Fin q) :
    z.state.rate a = 1 ∨ z.state.rate a = 2 ∨ z.state.rate a = 4 ∨ z.state.rate a = 8 := by
  unfold Incoming.rate baseRate baseFee priorFee
  dsimp only
  split_ifs <;> norm_num

theorem weightNN (z : Stopped.Term k q i x) : 0 ≤ z.weight := by
  rw [z.weight_eq]
  exact probNN _

theorem scalePositive (k : Fin 3) (j : Fin 44) : 0 < rateScale k j := by
  have base : 1 ≤ degreeScale k.val (j.val+1) := le_max_left _ _
  unfold rateScale
  exact div_pos (zero_lt_one.trans_le base) (by norm_num)

#print axioms rateTier
#print axioms weightNN
#print axioms scalePositive
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
