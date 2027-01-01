import R9aSearchBucketReads2752
import SignLogA5DescriptorMoves2752

/-! See R9aTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (menu_update baseAt)
open Stores.OwnerOffer.Callback (Resume)
open Reload (answeredAcross reload callbackHeap)
variable {A c : ℕ → ℕ} {L M : Finset (Slot h)} {b d : MachineState} {r : ℕ}

theorem Transfer.callbackAcross {x : Duo} (f : answeredAcross x h s u)
    (resume : Resume (rootTree h) (atOffer h s) u) : Transfer h s (reload h u) := by
  unfold answeredAcross at f
  refine ⟨?_,(Preserved.callback f.frame).pos,.inr resume.pos⟩
  intro i lo hi z off
  have := width h
  have span := spanStatic (i := i) (by omega) z off
  exact callbackHeap f _ (by omega)

#print axioms Transfer.callbackAcross
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
