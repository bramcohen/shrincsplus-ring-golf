import SignLogCapMomentCombinedPacketSite2752
import SignUpperOfferHash
import SignLogCapRowIndex2752
import SignLogCapPacket2752

/-! Recover a completed root-offer key from the four physical payload limbs. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows.Orders
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex)
set_option autoImplicit false
noncomputable section

def physicalOfferIndex (l : Layer) (s : MachineState) : Index :=
  Uniform2752.GiveUp.LogRows.payload.symm
    (fun j => Alias29.U2752.Signer.Scan.Stores.UpperOffer.words (parent l) s (j.val + 2))

/-- The payload always has an index; only the two header words need matching. -/
theorem physical_offer_packet_of_header (l : Layer) (p : Place) (s : MachineState)
    (h0 : Alias29.U2752.Signer.Scan.Stores.UpperOffer.words (parent l) s 0 =
      Alias29.U2752.OfferClass.words (rowIndex l).val (Uniform2752.GiveUp.LogRows.digit p (rowIndex l))
        (Uniform2752.GiveUp.LogRows.upperDigits p (rowIndex l))
        (Uniform2752.GiveUp.LogRows.payload (physicalOfferIndex l s)) 0)
    (h1 : Alias29.U2752.Signer.Scan.Stores.UpperOffer.words (parent l) s 1 =
      Alias29.U2752.OfferClass.words (rowIndex l).val (Uniform2752.GiveUp.LogRows.digit p (rowIndex l))
        (Uniform2752.GiveUp.LogRows.upperDigits p (rowIndex l))
        (Uniform2752.GiveUp.LogRows.payload (physicalOfferIndex l s)) 1) :
    Alias29.U2752.Signer.Scan.Stores.UpperOffer.query (parent l) s =
      completedOfferPacket l p (physicalOfferIndex l s) := by
  have limb (j : Fin 4) : Uniform2752.GiveUp.LogRows.payload (physicalOfferIndex l s) j =
      Alias29.U2752.Signer.Scan.Stores.UpperOffer.words (parent l) s (j.val + 2) := by
    simp [physicalOfferIndex]
  unfold Alias29.U2752.Signer.Scan.Stores.UpperOffer.query completedOfferPacket
    Alias29.U2752.OfferClass.packet
  apply congrArg (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide))
  funext n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact (limb 0).symm
  | 3 => exact (limb 1).symm
  | 4 => exact (limb 2).symm
  | 5 => exact (limb 3).symm
  | n+6 => rfl

/-- The installed field invariant supplies both physical header words. -/
theorem physical_offer_packet_of_fields (l : Layer) (p : Place) (s : MachineState)
    (fields : Alias29.U2752.SignerLog.Scan.OfferWire.FieldsAt s p) :
    Alias29.U2752.Signer.Scan.Stores.UpperOffer.query (parent l) s =
      completedOfferPacket l p (physicalOfferIndex l s) := by
  apply physical_offer_packet_of_header l p s
  · change (s.getMem (BitVec.ofNat 64 (4328 + 8 * (rowIndex l).val)) <<< (12 : Nat)) |||
        (parent l).tag = _
    rw [fields.digitAt]
    have tag := Alias29.U2752.SignerLog.Scan.OfferWire.tag p (rowIndex l)
    cases l <;> exact tag
  · have shifted := Alias29.U2752.SignerLog.Scan.OfferWire.shifted fields (rowIndex l)
    cases l <;> exact shifted

#print axioms physical_offer_packet_of_header
#print axioms physical_offer_packet_of_fields
end
end Alias29.U2752.LogCap.Price
