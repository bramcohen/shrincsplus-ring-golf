import HT3LaunchLazyLoaded2752
import HT3LazyFirstPreserves

/-! Statement and proofs; built by the lead before landing.

The start word of frame 129, the partner of frame 128, lies below the start word of frame 128 and outside
the two parent writes, so the insertion at frame 128 leaves it unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s x y u t v f : MachineState}

theorem right64_keep (d : Return256 m h s x y u)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    word f (addr 129) 0 = word u (addr 129) 0 := by
  have keep := b.keep_below_start (addr 129) (by decide)
    (by
      show _ < (word u (addr 128) 0).toNat
      rw [d.waiting.start]
      decide)
    (by unfold parentWrites; decide)
  rw [word, word, show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero, keep]

#print axioms right64_keep
end Alias29.U2752.HT3.Launch.Group.Lazy
