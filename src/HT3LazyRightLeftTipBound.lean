import HT3LazyRightStart32

/-! Statement and proofs; built by the lead before landing.

At the completed right tip of frame 521, the start word of frame 260 is the installed list address 0x4902f0, which is at most the left child destination 0x4bc690. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem right_left_tip_bound (root : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8) :
    (word f (addr 260) 0).toNat ≤ (0x4bc690 : Word).toNat := by
  rw [right_start32 root tip]
  decide

#print axioms right_left_tip_bound
end Alias29.U2752.HT3.Launch.Group.Lazy
