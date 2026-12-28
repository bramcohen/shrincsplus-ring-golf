import HT3LiveSaveStartWord
import HT3LiveExitStart
import TopHashStore

/-! Statement and proofs; built by the lead before landing.

After the twin scan from a state that saved the start of a tip frame, the start word of the frame is the
start of the tip before the save. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem saved_tip_start {t u v : MachineState} {j n : Nat} {a base : Word}
    (frame : u.getReg .x4 = Frames.addr j) (start : TopHash.start u = a)
    (mem : t.getMem (Frames.addr j) = u.getMem (Frames.addr j))
    (tframe : t.getReg .x4 = Frames.addr j) (out : TopTwins.Exit t v n base) :
    TopSeek.word v (Frames.addr j) 0 = a := by
  have h : TopSeek.word u (Frames.addr j) 0 = TopHash.start u := by
    rw [← TopSeek.first_eq]
    unfold TopSeek.first TopHash.start
    rw [frame]
  rw [out.start_word tframe, save_start_word mem, h, start]

#print axioms saved_tip_start
end Alias29.U2752.HT3.Launch.Group
