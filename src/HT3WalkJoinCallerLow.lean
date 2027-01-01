import HT3WalkCallerLowAway
import Top2752ScanJoinBatch
import Top2752ScanSep

/-! Statement and proofs; built by the lead before landing.

A join batch keeps every word below the packet. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_caller_low {j : Nat} {p : Word} (hj : j < 412) (low : p.toNat < 0x2000) :
    JoinKept j p := by
  refine ⟨caller_low_away hj low, fun e => ?_⟩
  have n := congrArg BitVec.toNat e
  rw [frame_nat (by omega : j < 824) (by omega : 24 < 64)] at n
  omega

#print axioms join_caller_low
end Alias29.U2752.Top.Mem
