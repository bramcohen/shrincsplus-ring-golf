import SignLogCapMomentCylinderExhaust2752
import SignLogCapMomentCombinedPacketSite2752

/-! Exhaust the combined data and root-offer packet trace under exact physical classification. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom model number)
set_option autoImplicit false
noncomputable section

theorem physical_combined_site_decode
    {D : Finset Query} {S : Finset D} {α : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (callDomain : ∀ q ∈ calls
      (hashOf ((m, mergeCyl S v z) : Sample D)) prog, q ∈ D)
    (matched : ∀ (prefix : List (Unread S ×
        (Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index)))
        (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => installedPacketSite l I p words q) z
        (cylinderKnown S v) prefix known →
      nextUnread known prog = some q →
      (∃ j : Fin (model (layerNumber l) (number (layerNumber l))).T,
        ((model (layerNumber l) (number (layerNumber l))).ask j words).map
          (Atom.query (load I) (layerNumber l) p) = some q) ∨
      (∃ x : Index, completedOfferPacket l p x = q)) :
    PhysicalSiteDecode prog (fun _ q => installedPacketSite l I p words q) z
      (cylinderKnown S v) := by
  apply physicalSiteDecode_of_static m v z prog (installedPacketSite l I p words)
  · intro prefix known q trace next
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    have held : Cyl S v (mergeCyl S v z) :=
      (cyl_mergeCyl_iff S v v z).mpr rfl
    have seed : (cylinderKnown S v).Agrees h := cylinderKnown_agrees m S v held
    have value (r : Unread S) : h r.val.val = z r := by
      rw [show h r.val.val = (mergeCyl S v z) r.val from hashOf_mem r.val]
      rw [mergeCyl, dif_neg r.property]
    have agree : known.Agrees h := (trace.requestPrefix seed value).2.1
    exact callDomain q (nextUnread_mem_calls known h prog q agree next)
  · intro prefix known q trace next
    rcases matched prefix known q trace next with ⟨j,asked⟩ | ⟨x,eq⟩
    · exact ⟨.inl j,installedPacketSite_data_at l I p words j q asked⟩
    · subst q
      exact ⟨.inr x,installedPacketSite_offer_at l I p words x⟩
  · intro q r idx hq hr
    exact installedPacketSite_unique l I p words q r idx hq hr

#print axioms physical_combined_site_decode
end
end Alias29.U2752.LogCap.Price
