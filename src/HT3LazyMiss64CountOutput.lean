import HT3LazyMiss64StartLow
import HT3LazyMiss64StartAligned
import HT3LazyMiss64Count
import HT3LazyMiss64Spare
import HT3LazyMiss64NodeClean
import HT3LazyMiss64CallerClean
import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

At the returned second draw of frame 128, frame 64 has an empty output record over the two parent
stores and the refilled writes: its node and caller words are untouched, the fit holds, its start
word is the installed list address above the heap base and aligned, the count is zero, and one more
record of 32 bytes fits. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000

variable {m : Mode} {h : Hash} {s u t v f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_count_output (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0)
    (modulus : ((Frames.w (Frames.modulus (64/2))).truncate 32).zeroExtend 64 = divisor 16) :
    Output f (addr 128 :: (addr 128 + 24) :: refilledWrites) 64 0 16 := by
  have spare := miss64_spare root b
  exact ⟨miss64_node_clean,miss64_caller_clean,by unfold Fits; decide,modulus,
    miss64_start_low root b,miss64_start_aligned root b,miss64_count root b,by omega⟩

#print axioms miss64_count_output
end Alias29.U2752.HT3.Launch.Group.Lazy
