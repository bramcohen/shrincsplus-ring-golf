import HT3LazyJoin32StartClean
import HT3LazyJoin32NodeClean
import HT3LazyJoin32CallerClean
import HT3LazyJoin32List
import HT3LazyJoin32Slot

/-! Statement and proofs; built by the lead before landing.

The join frame at 32 is an empty slot of the history over the group and its crossing: its start and
node words and the caller's finish word are untouched, its list is the installed address 0x2bbc30, the
parent modulus is the closed divisor of 32, the fit holds and the slot is valid. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join32_empty :
    emptyAt (parentWrites 65 ++ (groupWrites 131 ++ across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65)) 32 0x2bbc30 32 :=
  ⟨by decide,by decide,join32_start_clean,join32_node_clean,join32_caller_clean,
    Frames.join32_list,by decide +kernel,by unfold Fits; decide,join32_slot⟩

#print axioms join32_empty
end Alias29.U2752.HT3.Launch.Group
