import HT3LaunchOffer2752
import HT3LiveSavedCursor
import HT3LiveSeekStart

/-! Statement and proofs; built by the lead before landing.

After the seek step and the saved hash entry of an append tip, the scan register holds the older list
address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem AppendTip.saved_cursor {m : Mode} {u t v : MachineState} {j n : Nat} {a d : Word}
    {answer : BitVec 256} (b : AppendTip m u j a d n) (k : TopSeek.Kept u t)
    (pos : t.getReg .x4 = u.getReg .x4) (saved : TopHash.Saved t v answer (Frames.w n) 0 1) :
    v.getReg .x16 = a := by
  have low : 0x2060 ≤ (t.getReg .x4).toNat := by
    rw [pos]
    exact b.ready.nodeFrame.lo
  exact (saved.cursor_reg low).trans ((k.tip_start_eq pos).trans b.start)

#print axioms AppendTip.saved_cursor
end Alias29.U2752.HT3.Launch.Group
