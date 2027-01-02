import SignLogCapMomentInstalledPacketSlot2752
import SignLogCapMomentOfferPacketInverse2752

/-! Combine disjoint completed data and root-offer packet sites. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom model number)
set_option autoImplicit false
noncomputable section

theorem upperPacketSlot_offer_none (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (x : Index) :
    upperPacketSlot l I p words (completedOfferPacket l p x) = none := by
  cases lookup : upperPacketSlot l I p words (completedOfferPacket l p x) with
  | none => exact lookup
  | some j =>
    have asked := upperPacketSlot_some l I p words j (completedOfferPacket l p x) lookup
    cases atom : (model (layerNumber l) (number (layerNumber l))).ask j words with
    | none => simp [atom] at asked
    | some a =>
      have eq : a.query (load I) (layerNumber l) p = completedOfferPacket l p x := by
        simpa [atom] using asked
      exact (upperAtom_ne_completedOffer l I p a x eq).elim

def installedPacketSite (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q : Query) : Option (Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) :=
  match upperPacketSlot l I p words q with
  | some j => some (.inl j)
  | none => (offerPacketIndex l p q).map Sum.inr

theorem installedPacketSite_left_iff (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q : Query) (j : Fin (model (layerNumber l) (number (layerNumber l))).T) :
    installedPacketSite l I p words q = some (.inl j) ↔
      upperPacketSlot l I p words q = some j := by
  unfold installedPacketSite
  cases left : upperPacketSlot l I p words q with
  | none =>
    cases right : offerPacketIndex l p q <;> simp [left,right]
  | some k => simp [left]

theorem installedPacketSite_right_iff (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q : Query) (x : Index) :
    installedPacketSite l I p words q = some (.inr x) ↔
      upperPacketSlot l I p words q = none ∧ offerPacketIndex l p q = some x := by
  unfold installedPacketSite
  cases left : upperPacketSlot l I p words q with
  | none =>
    cases right : offerPacketIndex l p q <;> simp [left,right]
  | some k => simp [left]

theorem installedPacketSite_data_at (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (j : Fin (model (layerNumber l) (number (layerNumber l))).T) (q : Query)
    (asked : ((model (layerNumber l) (number (layerNumber l))).ask j words).map
      (Atom.query (load I) (layerNumber l) p) = some q) :
    installedPacketSite l I p words q = some (.inl j) :=
  (installedPacketSite_left_iff l I p words q j).mpr
    (upperPacketSlot_at l I p words j q asked)

theorem installedPacketSite_offer_at (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (x : Index) :
    installedPacketSite l I p words (completedOfferPacket l p x) = some (.inr x) :=
  (installedPacketSite_right_iff l I p words (completedOfferPacket l p x) x).mpr
    ⟨upperPacketSlot_offer_none l I p words x, offerPacketIndex_at l p x⟩

theorem installedPacketSite_unique (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q r : Query) (site : Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index)
    (hq : installedPacketSite l I p words q = some site)
    (hr : installedPacketSite l I p words r = some site) : q = r := by
  cases site with
  | inl j =>
    exact upperPacketSlot_unique l I p words q r j
      ((installedPacketSite_left_iff l I p words q j).mp hq)
      ((installedPacketSite_left_iff l I p words r j).mp hr)
  | inr x =>
    exact offerPacketIndex_unique l p q r x
      ((installedPacketSite_right_iff l I p words q x).mp hq).2
      ((installedPacketSite_right_iff l I p words r x).mp hr).2

#print axioms upperPacketSlot_offer_none
#print axioms installedPacketSite_offer_at
#print axioms installedPacketSite_unique
end
end Alias29.U2752.LogCap.Price
