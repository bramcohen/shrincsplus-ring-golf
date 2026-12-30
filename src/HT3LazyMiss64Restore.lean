import HT3LazyMiss64Spare
import HT3LazyOutputRestore

/-! Statement and proofs; built by the lead before landing.

After the returned draw of frame 64 that follows the second draw of frame 128, the output record of
frame 64 is restored over the two parent stores and the frame-128 writes, with one more entry. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v f t' v' z : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_restore (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0)
    (layout : Layout f ⟨64,1,false,0,0x3c3050,0x3c5790⟩)
    (output : Output f (addr 128 :: (addr 128 + 24) :: refilledWrites) 64 0 16)
    (c : Returned m h s f t' v' z ⟨64,1,false,0,0x3c3050,0x3c5790⟩
      (addr 128 :: (addr 128 + 24) :: refilledWrites) 0 16 0) :
    Output z (addr 64 :: (addr 64 + 24) :: (addr 128 :: (addr 128 + 24) :: refilledWrites))
      64 1 16 :=
  c.output_next layout output (miss64_spare root b)

#print axioms miss64_restore
end Alias29.U2752.HT3.Launch.Group.Lazy
