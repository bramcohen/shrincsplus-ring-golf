import HT3LazyJoin32NodeClean
import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

At a state whose live heap extends the installed heap over the writes of frame 32's history, the child
link word of frame 32 is still the address of frame 64: the word at the frame plus 16 is untouched, so
it is read back from the installed fields. -/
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

theorem miss32_left (fields : Frames.Fields 32 s)
    (live : LiveHeap s v (parentWrites 65 ++ (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65))) :
    TopSeek.word v (addr 32) 16 = addr 64 := by
  have node := frame_bounds (j := 32) (by omega) (by omega)
  have mem : ∀ q, untouched (parentWrites 65 ++ (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) q →
      v.getMem q = s.getMem q := by
    rintro q ⟨lo,hi,nm⟩
    simp only [List.mem_cons,not_or] at nm
    exact live.keep q (by omega) (by omega) nm.2.2
  have safe : untouched (parentWrites 65 ++ (groupWrites 131 ++
      across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65))
      (addr 32 + alignToDword (BitVec.ofNat 64 16)) := by
    rw [show alignToDword (BitVec.ofNat 64 16) = 16 by decide]
    exact join32_node_clean
  rw [live_word mem 32 16 node.1.align safe]
  have l := fields.left
  rw [if_pos (by decide)] at l
  show (s.getWord32 (addr 32 + 16)).zeroExtend 64 = addr 64
  rw [l]
  decide +kernel

#print axioms miss32_left
end Alias29.U2752.HT3.Launch.Group
