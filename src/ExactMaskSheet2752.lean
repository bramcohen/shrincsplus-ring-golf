import ExactMaskPatch2752
import Uniform2754ChainCompactHigh

namespace Alias29.PairLite.Tape.P1
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile

def fromSheet (q b z : Nat) (R : Rates) (S : Compact.Sheet) : Rates :=
  patched q (chooseMask z) R (Compact.output b S) (Compact.output b S)

theorem sheetStep {q D n z : Nat} {K : Program} {B : Rates} {S : Compact.Sheet}
    (p : K (10-n) = chooseMask z) (h : Below (play K q D n) B)
    (u : wideOK q (joinedStep 16 (10-n) q D B) (Compact.output (10-n) S) = true)
    (v : rowsOK z (joinedStep 16 (10-n) q D B) (Compact.output (10-n) S) 0 81 = true) :
    Below (play K q D (n+1))
      (fromSheet q (10-n) z (joinedStep 16 (10-n) q D B) S) :=
  patchStep p h u v
#print axioms sheetStep

namespace TrialSeven
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def mask : Nat := 0x820000000000031800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000800c30000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000020800000020821860000021800861800000000000000000000000000000000000000000000000000000800000000000830000000000030c00000000000c30000020830831c00001831c31c700000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000410000000410410c00000010010c3000000000000000000000000000000000000000000000000000020800000000800820000000000041000000000000820000020860861800001821021860000000000000000000000000020000000000000800000000021c70000020820831c00000020021860000020820871c00801c71c71c70060871c61cf3c000000000000000000000000218000000000008200000008008618000008218218600000010010c30000018610218600608618e18e38018638630638e
def candidate : Compact.Sheet := (eval% Compact.build 16 10 7 8 (Compact.terminal 7))
def initial := memo (fastFinish 7)
def raw := joinedStep 16 10 7 8 initial

theorem wide : wideOK 7 raw (Compact.output 10 candidate) = true := by decide +kernel
#print axioms wide

theorem r0 : rowsOK mask raw (Compact.output 10 candidate) 0 9 = true := by decide +kernel
#print axioms r0
theorem r9 : rowsOK mask raw (Compact.output 10 candidate) 9 19 = true := by decide +kernel
#print axioms r9
theorem r19 : rowsOK mask raw (Compact.output 10 candidate) 19 54 = true := by decide +kernel
#print axioms r19
theorem r54 : rowsOK mask raw (Compact.output 10 candidate) 54 81 = true := by decide +kernel
#print axioms r54

theorem rows : rowsOK mask raw (Compact.output 10 candidate) 0 81 = true :=
  rowsOK_join r0 (rowsOK_join r9 (rowsOK_join r19 r54))
#print axioms rows

theorem firstStep (K : Program) (p : K 10 = chooseMask mask) :
    Below (play K 7 8 1) (fromSheet 7 10 mask raw candidate) := by
  refine sheetStep (n := 0) (q := 7) (D := 8) (K := K) (z := mask)
    (B := initial) (S := candidate) p ?_ wide rows
  rw [play, initial, memoEq, fastFinishEq]
  exact fun _ _ _ _ _ _ => le_rfl
#print axioms firstStep
end TrialSeven
end Alias29.PairLite.Tape.P1
