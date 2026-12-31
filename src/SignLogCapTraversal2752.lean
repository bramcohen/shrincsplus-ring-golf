import SignLogCapOfferModels2752
import SignLogCapMeeting2752
import SignLogCapOwnerHeap2752

/-! See docs/reduction/SignLogCapTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent Again)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (digit upperDigits payload)
open Uniform2752.GiveUp.LogRows.Orders (Index Root pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.Stream (Model Rounds Complete)
open TargetStages (rowIndex basePlace)
open TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (AtPair Heap Handle Prepared slots pad)
open Stores.OwnerOffer (Tree)
open Alias29.Shortage (Ans)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {p : Place} {h : Hash} {r : Root} {s : MachineState}

theorem lower_visits {c : Fin (newCT (parent l).idx)} :
    Offers.Visits h l c (answer h p (rowIndex l)) (Complete (lowerModel h p l c)) := by
  intro s x xs init _
  obtain ⟨u,⟨path,pc,clear,carry,fields,⟨pair,rfl,words⟩⟩,next⟩ := init.head
  refine ⟨u,path,pc,clear,carry,?_,next⟩
  exact congrArg h (lower fields words)

theorem lower_order {c : Fin (newCT (parent l).idx)}
    (cost : Offers.FirstAfter h (basePlace p l) l s)
    (body : ∀ u v, LowerFrames.Leaf l (Attached.resultPC l) s u → Leaf.Built l h u v →
      ∀ w, LogHeap.First l v w → ∃ A,
        Rounds (lowerModel h p l c) r (rowIndex l) A ∧ A 0 w) :
    Offers.OrderedAfter h (basePlace p l) l c (answer h p (rowIndex l)) (r.order (rowIndex l)) s := by
  apply cost.ordered
  intro u v lead built w first
  obtain ⟨A,rounds,start⟩ := body u v lead built w first
  exact ⟨_,lower_visits,rounds.complete start⟩

end
end Alias29.U2752.SignerLog.Scan.OfferWire
