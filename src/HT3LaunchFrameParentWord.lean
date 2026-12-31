import HT3LaunchGroupFields2752
import HT3FrameParentReadback

/-! Statement and proofs; built by the lead before landing.

The parent field of an installed frame, read from a live heap that agrees with it outside the writes, is the address of the parent frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem parent_word_live {u y : MachineState} {w : List Word} {j : Nat}
    (fields : Frames.Fields j y) (lo : 1 ≤ j) (hi : j < 824)
    (safe : untouched w (addr j + 16))
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    TopSeek.word u (addr j) 20 = addr (j/2) := by
  have bounds := frame_bounds lo hi
  obtain ⟨_,_,al⟩ := bounds.1
  have align : alignToDword (BitVec.ofNat 64 20) = 16 := by decide
  have safe' : untouched w (addr j + alignToDword (BitVec.ofNat 64 20)) := by
    rw [align]; exact safe
  rw [live_word mem j 20 al safe']
  exact fields.parent_readback hi

#print axioms parent_word_live
end Alias29.U2752.HT3.Launch.Group
