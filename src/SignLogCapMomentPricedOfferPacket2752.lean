import SignLogCapMomentSharedPricedA5Offers2752
import SignLogCapMomentCatalogueCompletion2752

/-! Export the physical packet equality from the priced root-read argument. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent Preserved)
open Alias29.U2752.LogHeap.Logical (Inputs Heap RootHit tagged_mem)
open Alias29.U2752.LogHeap.Logical.Traverse (NativeOffer)
open Alias29.U2752.LogHeap.Logical.Upper (rootPair root_limbs fields_safe)
open Uniform2752.GiveUp.LogRows.Orders (Index pack)
open Alias29.U2752.LogCap.Price (completedOfferPacket)
set_option autoImplicit false
noncomputable section

theorem Entry.completed_offer_packet {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} (entry : Entry x d w l y u s)
    (I : Inputs) (H : Heap) (t : MachineState) (j : ℕ)
    (hit : RootHit l I H t) (frame : Preserved s t)
    (lt : j < (H.frame (H.pa 1)).recs.length)
    (link : (H.frame 1).cur = (Alias29.U2752.LogHeap.Logical.recAddr l (H.pa 1) j + 28).truncate 32) :
    Alias29.U2752.Signer.Scan.Stores.UpperOffer.query (parent l) t =
      completedOfferPacket l x.p (pack (rootPair H j)) := by
  have fields : OfferWire.FieldsAt t x.p :=
    OfferWire.fields entry.req.coords
      (fun q hq => (frame q (fields_safe hq)).trans (entry.req.fields q hq))
  exact OfferWire.lower_at (l := l) fields (root_limbs hit lt link)

theorem Entry.native_offer_packet {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} (entry : Entry x d w l y u s)
    (I : Inputs) (offer : NativeOffer l I) (frame : Preserved s offer.state) :
    ∃ key : Index, offer.packet = completedOfferPacket l x.p key := by
  obtain ⟨_,mem,link,_,_⟩ := offer.hit.partner
  obtain ⟨j,lt,rfl⟩ := tagged_mem mem
  exact ⟨pack (rootPair offer.heap j),
    entry.completed_offer_packet I offer.heap offer.state j offer.hit frame lt link⟩

#print axioms Entry.completed_offer_packet
#print axioms Entry.native_offer_packet
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
