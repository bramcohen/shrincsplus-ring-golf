import HT3LazyJoin65StartClean
import HT3LazyJoin65NodeClean
import HT3LazyJoin65CallerClean
import HT3LazyJoin65List
import HT3LazyJoin65Slot

/-! Statement and proofs; built by the lead before landing.

The join frame at 65 is an empty slot of the history over the group and its crossing: its start and
node words and the caller's finish word are untouched, its list is the installed address 0x3238b0, the
parent modulus is the closed divisor of 16, the fit holds and the slot is valid. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join65_empty :
    emptyAt (groupWrites 131 ++ across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 65 0x3238b0 16 :=
  ⟨by decide,by decide,join65_start_clean,join65_node_clean,join65_caller_clean,
    Frames.join65_list,by decide +kernel,by unfold Fits; decide,join65_slot⟩

#print axioms join65_empty
end Alias29.U2752.HT3.Launch.Group
