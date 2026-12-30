import Uniform2754PairedLowQ6Half
import Uniform2754PairedLowQ6Check
import Uniform2754PairedLowCacheEq
import ShrinkMaskTests2752
namespace Alias29.PairLite.Tape.P1.TrialM3
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
def commonMask : Nat := 0x400000000000010000000010410c00000000410430000000010410c00000410c30c70000000000000000000000000010000000000000400000000410430000000010410c00000410c30c70000010430c31c00000410c30c70010430c71c73c00000000000000000000000000400000000000010000000010410c00000000410430000010430c31c00000410c30c70000010430c31c00410c31c71cf0000000000000400000000410430000000010410c00000410c30c70000010430c31c00410c31c71cf0010430c71c73c00410c31c71cf0430c71cf3cf7c00000000000010000000010410c00000000410430000010430c31c00000410c30c70010430c71c73c00410c31c71cf0010430c71c73c10c31c73cf3df0000000010410c00000410c30c70000010430c31c00410c31c71cf0010430c71c73c10c31c73cf3df0430c71cf3cf7c10c31c73cf3df0c71cf3df7dffc00000000410430000010430c31c00000410c30c70010430c71c73c00410c31c71cf0430c71cf3cf7c10c31c73cf3df0430c71cf3cf7c31c73cf7df7ff0000000010410c00000410c30c70000010430c31c00410c31c71cf0010430c71c73c10c31c73cf3df0430c71cf3cf7c10c31c73cf3df0c71cf3df7dffc00000410c30c70010430c71c73c00410c31c71cf0430c71cf3cf7c10c31c73cf3df0c71cf3df7dffc31c73cf7df7ff0c71cf3df7dffc73cf7dfffffff
def base := sparseRoll registered 16 6 8 3
def cols := MaskColumns.offers TrialM3.commonMask base
def edge := lookup cols base
theorem checked : test base cols 0 9 = true :=
  MaskColumns.slice_of_fits (mask:=TrialM3.commonMask) (B:=base) (lo:=0) (n:=9) (by decide +kernel) (by decide)
#print axioms checked
end Alias29.PairLite.Tape.P1.TrialM3
namespace Alias29.PairLite.Tape.P1.TrialM6
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
def base := restart 16 6 8 3 TrialM3.edge 3
def cols := MaskColumns.offers TrialM3.commonMask base
def edge := lookup cols base
theorem checked : test base cols 0 9 = true :=
  MaskColumns.slice_of_fits (mask:=TrialM3.commonMask) (B:=base) (lo:=0) (n:=9) (by decide +kernel) (by decide)
#print axioms checked
end Alias29.PairLite.Tape.P1.TrialM6

namespace Alias29.PairLite.Tape.P1
theorem sameStageThree : TrialM3.edge = Q6M3.edge :=
  (lookupEq TrialM3.checked).trans (lookupEq Q6M3.checked).symm

theorem sameStageSix : TrialM6.edge = Q6M6.edge := by
  have b : TrialM6.base = Q6M6.base := by
    unfold TrialM6.base Q6M6.base
    rw [sameStageThree]
  exact (lookupEq TrialM6.checked).trans (b.trans (lookupEq Q6M6.checked).symm)

#print axioms sameStageThree
#print axioms sameStageSix
end Alias29.PairLite.Tape.P1
