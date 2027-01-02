import SignLogCapMomentSharedPricedA5Offers2752
import SignLogCapMomentCatalogueCompletion2752

/-! Export the physical packet equality from the priced root-read argument. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent Preserved)
open Alias29.U2752.LogHeap.Logical (Inputs Heap RootHit H₀ tagged_mem)
open Alias29.U2752.LogHeap.Logical.Traverse
open Alias29.U2752.LogHeap.Logical.Upper (Walk Catalog line rootPair root_limbs fields_safe)
open Uniform2752.GiveUp.LogRows.Orders (Label Index pack)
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

private theorem Entry.priced_packet_round {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} {I : Inputs} {H : Heap} {M : ℕ → List Label}
    {key : Index} {keys : List Index} (entry : Entry x d w l y u s)
    (cat : Catalog l I x.h M) (round : NativeOfferRound l I x.h H)
    (start : Walk l M ⟨H,.seek,L₀⟩ (key::keys))
    (frame : Preserved s round.state) :
    round.offer.packet = completedOfferPacket l x.p key ∧
      Walk l M ⟨round.offer.heap,.seek,L₀⟩ keys := by
  let c : Config := ⟨H,.seek,L₀⟩
  let P := detPhases (I := I) (h := x.h) (Offer := RootHit l I)
    (books_true l) (fun _ _ r => r)
  have init : P.Real c round.start := ⟨⟨round.seek,trivial,round.shape⟩,fun no => by cases no⟩
  have reached := (P.reach (fun q => Walk l M q (key::keys))
    (fun q t live go inv => cat.step q t key keys live go inv)
    init start round.stop.early round.n le_rfl).1
  obtain ⟨_,tail,j,lt,link,head⟩ := reached.emit round.stop.done
  have packet := entry.completed_offer_packet I round.offer.heap round.state j
    round.hit frame lt link
  constructor
  · rw [head]
    exact packet
  · exact tail

/-- Physical packets and predicted root keys agree over their common prefix. -/
theorem Entry.native_offer_packets_common_prefix {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} {I : Inputs} {M : ℕ → List Label}
    {H : Heap} {qs : List Query} {offers : List (NativeOffer l I)}
    (entry : Entry x d w l y u s) (cat : Catalog l I x.h M)
    (tape : NativeOfferTape l I x.h H qs offers) {keys : List Index}
    (start : Walk l M ⟨H,.seek,L₀⟩ keys)
    (frames : ∀ r ∈ offers, Preserved s r.state) :
    (offers.map NativeOffer.packet).take keys.length =
      (keys.map (completedOfferPacket l x.p)).take offers.length := by
  induction tape generalizing keys with
  | miss => simp
  | final round =>
    cases keys with
    | nil => simp
    | cons key rest =>
      obtain ⟨packet,_⟩ := entry.priced_packet_round cat round start
        (frames round.offer (by simp))
      simp [packet]
  | more round _ _ ih =>
    cases keys with
    | nil => simp
    | cons key rest =>
      obtain ⟨packet,next⟩ := entry.priced_packet_round cat round start
        (frames round.offer (by simp))
      have tail := ih next (fun r mem => frames r (List.mem_cons_of_mem _ mem))
      simp [packet,tail]

/-- The catalogue order supplies the initial walk for that packet comparison. -/
theorem Entry.native_offer_packets_from_catalogue {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} {I : Inputs} {M : ℕ → List Label}
    {qs : List Query} {offers : List (NativeOffer l I)} {keys : List Index}
    (entry : Entry x d w l y u s) (cat : Catalog l I x.h M)
    (tape : NativeOfferTape l I x.h H₀ qs offers)
    (order : keys <+: (line l M 1).allPairs.map pack)
    (frames : ∀ r ∈ offers, Preserved s r.state) :
    (offers.map NativeOffer.packet).take keys.length =
      (keys.map (completedOfferPacket l x.p)).take offers.length :=
  entry.native_offer_packets_common_prefix cat tape (walk_zero_seek order) frames

#print axioms Entry.completed_offer_packet
#print axioms Entry.native_offer_packet
#print axioms Entry.native_offer_packets_common_prefix
#print axioms Entry.native_offer_packets_from_catalogue
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
