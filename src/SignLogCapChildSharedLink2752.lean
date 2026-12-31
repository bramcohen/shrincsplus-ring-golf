import SignLogCapChildSharedWord2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

theorem linkAnswer (a : Tagged s) (p : Port s) (tag : s.getReg .x28 - 256 = w (Base i j + 256*n))
    (lo : 2 ≤ j) (hi : j ≤ 45) (col : i < 2049) (deg : n ≤ 255) (ok : Same h g) :
    answer g (link.res.toState s) = answer h (link.res.toState s) := by
  have head : (link.res.toState s).getMem 4096 = s.getMem 4096 := by
    simp [Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,p.input]
  have ser : (link.res.toState s).getMem 4104 = s.getReg .x28 - 256 := by
    simp [BitVec.sub_eq_add_neg,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,BinOp.eval,p.input]
  have hdr : Tagged (link.res.toState s) := by unfold Tagged; rw [head]; exact a
  have hit := early (s := link.res.toState s) ⟨p.mode,p.input,p.len,p.output⟩ hdr (ser.trans tag) lo hi col deg
  exact congrArg (writeHash _) (ok _ hit)

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
