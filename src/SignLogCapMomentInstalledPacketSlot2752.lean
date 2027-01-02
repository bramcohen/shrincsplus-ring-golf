import SignLogCapMomentMappedPacketSlot2752
import SignLogCapMomentCatalogueCompletion2752

/-! The completed installed atom schedule has a physical packet-to-slot inverse. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom model number)
open Alias29.Shortage (Ans)
set_option autoImplicit false
noncomputable section

def upperPacketSlot (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q : Query) : Option (Fin (model (layerNumber l) (number (layerNumber l))).T) :=
  let k := layerNumber l
  let U := model k (number k)
  let packet : Atom ↪ Query :=
    ⟨Atom.query (load I) k p, Atom.query_inj (load I) k p⟩
  U.mappedPacketSlot packet words q

theorem upperPacketSlot_at (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (j : Fin (model (layerNumber l) (number (layerNumber l))).T) (q : Query)
    (asked : ((model (layerNumber l) (number (layerNumber l))).ask j words).map
      (Atom.query (load I) (layerNumber l) p) = some q) :
    upperPacketSlot l I p words q = some j := by
  let k := layerNumber l
  let U := model k (number k)
  let packet : Atom ↪ Query :=
    ⟨Atom.query (load I) k p, Atom.query_inj (load I) k p⟩
  change U.mappedPacketSlot packet words q = some j
  exact U.mappedPacketSlot_at packet words j q asked

theorem upperPacketSlot_some (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (j : Fin (model (layerNumber l) (number (layerNumber l))).T) (q : Query)
    (mapped : upperPacketSlot l I p words q = some j) :
    ((model (layerNumber l) (number (layerNumber l))).ask j words).map
      (Atom.query (load I) (layerNumber l) p) = some q := by
  let k := layerNumber l
  let U := model k (number k)
  let packet : Atom ↪ Query :=
    ⟨Atom.query (load I) k p, Atom.query_inj (load I) k p⟩
  change U.mappedPacketSlot packet words q = some j at mapped
  exact U.mappedPacketSlot_some packet words j q mapped

theorem upperPacketSlot_unique (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q r : Query) (j : Fin (model (layerNumber l) (number (layerNumber l))).T)
    (hq : upperPacketSlot l I p words q = some j)
    (hr : upperPacketSlot l I p words r = some j) : q = r := by
  let k := layerNumber l
  let U := model k (number k)
  let packet : Atom ↪ Query :=
    ⟨Atom.query (load I) k p, Atom.query_inj (load I) k p⟩
  change U.mappedPacketSlot packet words q = some j at hq
  change U.mappedPacketSlot packet words r = some j at hr
  exact U.mappedPacketSlot_unique packet words q r j hq hr

#print axioms upperPacketSlot_at
#print axioms upperPacketSlot_some
#print axioms upperPacketSlot_unique
end
end Alias29.U2752.LogCap.Price
