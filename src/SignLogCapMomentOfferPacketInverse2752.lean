import SignLogCapMomentCatalogueCompletion2752

/-! A fixed inverse for the completed physical root offer packets. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders (Index)
set_option autoImplicit false
noncomputable section

def offerPacketIndex (l : Layer) (p : Place) (q : Query) : Option Index := by
  classical
  exact if hit : ∃ x : Index, completedOfferPacket l p x = q then
    some (Classical.choose hit) else none

theorem offerPacketIndex_at (l : Layer) (p : Place) (x : Index) :
    offerPacketIndex l p (completedOfferPacket l p x) = some x := by
  unfold offerPacketIndex
  split_ifs with hit
  · have chosen : completedOfferPacket l p (Classical.choose hit) =
        completedOfferPacket l p x := Classical.choose_spec hit
    have same := completedOfferPacket_injective l p chosen
    rw [same]
  · exact (hit ⟨x,rfl⟩).elim

theorem offerPacketIndex_some (l : Layer) (p : Place) (q : Query) (x : Index)
    (mapped : offerPacketIndex l p q = some x) : completedOfferPacket l p x = q := by
  unfold offerPacketIndex at mapped
  split_ifs at mapped with hit
  · have same : Classical.choose hit = x := Option.some.inj mapped
    rw [← same]
    exact Classical.choose_spec hit
  · cases mapped

theorem offerPacketIndex_unique (l : Layer) (p : Place) (q r : Query) (x : Index)
    (hq : offerPacketIndex l p q = some x)
    (hr : offerPacketIndex l p r = some x) : q = r := by
  have first := offerPacketIndex_some l p q x hq
  have second := offerPacketIndex_some l p r x hr
  exact first.symm.trans second

#print axioms offerPacketIndex_at
#print axioms offerPacketIndex_unique
end
end Alias29.U2752.LogCap.Price
