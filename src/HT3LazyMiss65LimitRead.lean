import HT3LazyMiss65LimitClean
import HT3LazyMiss65Left

/-! Statement and proofs; built by the lead before landing.

The limit word of the installed frame 65, at the frame plus 8, is still the installed limit at a live heap over the completed frame-65 history: it is untouched, so it is read back from the installed fields. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s v : MachineState}

theorem miss65_limit_read (fields : Frames.Fields 65 s)
    (live : LiveHeap s v (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) :
    TopSeek.word v (addr 65) 8 = ((Frames.limit 65 (Frames.lists 65)).truncate 32).zeroExtend 64 := by
  have node := frame_bounds (j := 65) (by omega) (by omega)
  have mem : ∀ q, untouched (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) q →
      v.getMem q = s.getMem q := by
    rintro q ⟨lo,hi,nm⟩
    simp only [List.mem_cons,not_or] at nm
    exact live.keep q (by omega) (by omega) nm.2.2
  have safe : untouched (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)
      (addr 65 + alignToDword (BitVec.ofNat 64 8)) := by
    rw [show alignToDword (BitVec.ofNat 64 8) = 8 by decide]
    exact miss65_limit_clean
  rw [live_word mem 65 8 node.1.align safe]
  exact congrArg (BitVec.zeroExtend 64) fields.limit

#print axioms miss65_limit_read
end Alias29.U2752.HT3.Launch.Group
