import SignLogCapMomentCatalogueCompletion2752

/-! Invert the installed atom packet encoding before assigning model slots. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
set_option autoImplicit false
noncomputable section

def atomPacketIndex (l : Layer) (I : Inputs) (p : Place) (q : Query) : Option Atom := by
  classical
  exact if hit : ∃ a : Atom, a.query (load I) (layerNumber l) p = q then
    some (Classical.choose hit) else none

theorem atomPacketIndex_at (l : Layer) (I : Inputs) (p : Place) (a : Atom) :
    atomPacketIndex l I p (a.query (load I) (layerNumber l) p) = some a := by
  unfold atomPacketIndex
  split_ifs with hit
  · have chosen : (Classical.choose hit).query (load I) (layerNumber l) p =
        a.query (load I) (layerNumber l) p := Classical.choose_spec hit
    have same := Atom.query_inj (load I) (layerNumber l) p chosen
    rw [same]
  · exact (hit ⟨a,rfl⟩).elim

theorem atomPacketIndex_some (l : Layer) (I : Inputs) (p : Place)
    (q : Query) (a : Atom) (mapped : atomPacketIndex l I p q = some a) :
    a.query (load I) (layerNumber l) p = q := by
  unfold atomPacketIndex at mapped
  split_ifs at mapped with hit
  · have same : Classical.choose hit = a := Option.some.inj mapped
    rw [← same]
    exact Classical.choose_spec hit
  · cases mapped

theorem atomPacketIndex_unique (l : Layer) (I : Inputs) (p : Place)
    (q r : Query) (a : Atom)
    (hq : atomPacketIndex l I p q = some a)
    (hr : atomPacketIndex l I p r = some a) : q = r := by
  have first := atomPacketIndex_some l I p q a hq
  have second := atomPacketIndex_some l I p r a hr
  exact first.symm.trans second

theorem atomPacketIndex_offer_none (l : Layer) (I : Inputs) (p : Place)
    (x : Uniform2752.GiveUp.LogRows.Orders.Index) :
    atomPacketIndex l I p (completedOfferPacket l p x) = none := by
  unfold atomPacketIndex
  split_ifs with hit
  · exact (upperAtom_ne_completedOffer l I p (Classical.choose hit) x
      (Classical.choose_spec hit)).elim
  · rfl

#print axioms atomPacketIndex_at
#print axioms atomPacketIndex_unique
#print axioms atomPacketIndex_offer_none
end
end Alias29.U2752.LogCap.Price
