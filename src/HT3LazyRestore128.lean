import HT3LazySpare128
import HT3LazyOutputRestore

/-! Statement and proofs; built by the lead before landing.

After the returned second draw of frame 128, the output record of frame 128 is restored: the returned
state has the output of frame 128 over the two parent stores and the refilled writes, with one more
entry. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x y u t v z : MachineState}

theorem restore128 (d : Return256 m h s x y u)
    (b : Returned m h s u t v z draw128 refilledWrites 1 16 0) :
    Output z (addr 128 :: (addr 128 + 24) :: refilledWrites) 128 2 16 := by
  obtain ⟨_,l,o⟩ := inputs128 d
  exact b.output_next l o (spare128 d)

#print axioms restore128
end Alias29.U2752.HT3.Launch.Group.Lazy
