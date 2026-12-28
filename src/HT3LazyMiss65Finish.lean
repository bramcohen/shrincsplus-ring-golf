import HT3LazyJoin65StartClean
import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

The finish word of the installed frame 65, at the frame plus 4, is still the installed list address at a live heap over the completed frame-65 history: its aligned doubleword is the start word, which is untouched. -/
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

theorem miss65_finish (fields : Frames.Fields 65 s)
    (live : LiveHeap s v (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) :
    TopSeek.word v (addr 65) 4 = ((Frames.lists 65).truncate 32).zeroExtend 64 := by
  have node := frame_bounds (j := 65) (by omega) (by omega)
  have mem : ∀ q, untouched (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) q →
      v.getMem q = s.getMem q := by
    rintro q ⟨lo,hi,nm⟩
    simp only [List.mem_cons,not_or] at nm
    exact live.keep q (by omega) (by omega) nm.2.2
  have safe : untouched (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)
      (addr 65 + alignToDword (BitVec.ofNat 64 4)) := by
    rw [show alignToDword (BitVec.ofNat 64 4) = 0 by decide]
    exact join65_start_clean
  rw [live_word mem 65 4 node.1.align safe]
  exact congrArg (BitVec.zeroExtend 64) fields.finish

#print axioms miss65_finish
end Alias29.U2752.HT3.Launch.Group
