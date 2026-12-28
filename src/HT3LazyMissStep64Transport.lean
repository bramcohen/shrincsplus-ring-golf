import HT3LazyReturn256Step64
import HT3LazyStep64Keep

/-! Statement and proofs; built by the lead before landing.

The step word of frame 64 after the frame 128 insertion equals its value before the second record append
of frame 256: the insertion keeps it and the append keeps it. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x y u t v f : MachineState}

theorem miss_step64_transport (d : Return256 m h s x y u)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    word f (addr 64) 24 = word x (addr 64) 24 :=
  (step64_keep d b).trans (Group.return256_step64 d)

#print axioms miss_step64_transport
end Alias29.U2752.HT3.Launch.Group.Lazy
