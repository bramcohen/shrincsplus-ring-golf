import SignLogCapChildRingWords2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

theorem pairBound (s : MachineState) (dst : s.getReg .x12 = 4160) (r : s.getReg .x3 = 131) :
    Fits (readPair.res.toState s) 131 := by
  have p := packedBound (s.getMem (s.getReg .x12 + 0)) (s.getMem (s.getReg .x12 + 8))
    (s.getMem (s.getReg .x12 + 16)) (s.getReg .x3) (by rw [r]; decide)
  rw [show (s.getReg .x3).toNat = 131 by rw [r]; rfl] at p
  simpa [Fits,Result.toState_getReg,readPair.res,RegFile.get,E.eval,BinOp.eval,dst] using p

theorem linkBound (s : MachineState) (dst : s.getReg .x12 = 4160) (r : s.getReg .x3 ≠ 0) :
    Fits (readLink.res.toState s) (s.getReg .x3).toNat := by
  have p := packedBound (s.getMem (s.getReg .x12 + 0)) (s.getMem (s.getReg .x12 + 8))
    (s.getMem (s.getReg .x12 + 16)) (s.getReg .x3) r
  simpa [Fits,Result.toState_getReg,readLink.res,RegFile.get,E.eval,BinOp.eval,dst] using p

def Base (i j : Nat) := i*2^14 + (j*2^26 + 256)

theorem wideMiss (i j : Nat) (_col : i < 2049) (_other : j < 2049)
    (small : d ≤ 13) : w (Base i 45 + 256*34) ≠ w (Base j 45 + 256*d) := by
  intro eq
  have e := congrArg BitVec.toNat eq
  unfold w Base at e
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  omega

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
