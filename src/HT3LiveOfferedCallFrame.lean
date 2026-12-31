import HT3LaunchOffer2752
import HT3LiveSavedFrame

/-! Statement and proofs; built by the lead before landing.

The state saved by an offered join keeps the frame register of the state before the offer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Offered.call_frame {m : Mode} {h : Hash} {u v y : MachineState} {j : Nat} {a d : Word} {n : Nat}
    (b : Offered m h u v j a d n)
    (saved : TopHash.Saved y v (tipAnswer h u) (Frames.w n) 0 1) :
    y.getReg .x4 = u.getReg .x4 :=
  saved.frame_reg.symm.trans (b.frame.trans b.input.frame.symm)

#print axioms Offered.call_frame
end Alias29.U2752.HT3.Launch.Group
