import HT3LiveTipSlot
import HT3LiveTipStart

/-! Statement and proofs; built by the lead before landing.

At a seek state on frame j, an empty parent update gives a tip nonce of zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem live_tip_nonce (a : Seeking m s u w j)
    (e : EmptyParent u (Frames.addr j) (Frames.addr (j/2)) d 1) : TopHash.nonce u = 0 := by
  change (TopHash.slot u - TopHash.start u) >>> (5 : Nat) = 0
  rw [live_tip_slot a e, live_tip_start a e, BitVec.sub_self]
  first | done | rfl | simp

#print axioms live_tip_nonce
end Alias29.U2752.HT3.Launch.Group
