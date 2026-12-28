import HT3LazyReturn256Right64
import HT3LazyRight64Keep

/-! Statement and proofs; built by the lead before landing.

The start word of frame 129 after the frame 128 insertion equals its value before the second record append
of frame 256: the insertion keeps it and the append keeps it. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x y u t v f : MachineState}

theorem miss_right64_transport (d : Return256 m h s x y u)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    word f (addr 129) 0 = word x (addr 129) 0 :=
  (right64_keep d b).trans (Group.return256_right64 d)

#print axioms miss_right64_transport
end Alias29.U2752.HT3.Launch.Group.Lazy
