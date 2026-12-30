import R3uExit2752
import SignLogUpperRead2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Request)
open Signer.Scan.Attached.Route.LowerCall (parent Environment slots)
open Signer.Scan (allCounts)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (stop successPC missPC)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders (Index Label pack Root)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.SearchCost (lost)
open Alias29.Shortage (Ans)
open Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layer} {I : Inputs} {h : Hash} {p : Place}
  {o s v w u old decoded : MachineState} {n k m : ℕ}
  {c : Fin (newCT (parent l).idx)} {f : Index → Ans} {xs : List Index}

open Uniform2752.GiveUp.LogRows (addr digit upperDigits payload)
open SignerLog.Scan.TargetStages (rowIndex fits_credit)
open Alias29.U2752.OfferClass (packet)

theorem paid_packet {y : Place} {x : Label × Label}
    (fields : OfferWire.FieldsAt s y) (limbs : OfferWire.Limbs s x) (l : Layer) :
    Signer.Scan.Stores.UpperOffer.query (parent l) s =
      packet (rowIndex l).val (digit y (rowIndex l)) (upperDigits y (rowIndex l))
        (payload (pack x)) := by
  rw [Uniform2752.GiveUp.LogRows.Orders.payload_pack]
  unfold Signer.Scan.Stores.UpperOffer.query packet
  congr 1
  funext j
  match j with
  | 0 =>
    change (s.getMem (BitVec.ofNat 64 (4328+8*(rowIndex l).val)) <<< (12 : Nat)) |||
      (parent l).tag = _
    rw [fields.digitAt]
    have ht := OfferWire.tag y (rowIndex l)
    cases l <;> exact ht
  | 1 =>
    have sh := OfferWire.shifted fields (rowIndex l)
    cases l <;> exact sh
  | 2 => exact limbs.left0
  | 3 => exact limbs.left1
  | 4 => exact limbs.right0
  | 5 => exact limbs.right1
  | _+6 => rfl

theorem paid_header {y : Place}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p) :
    digit y (rowIndex l) = digit p (rowIndex l) ∧
      upperDigits y (rowIndex l) = upperDigits p (rowIndex l) := by
  cases l with
  | ht0 =>
    have e : y.2 = p.2 := Uniform2752.Reuse.Mask.Addr.branch.inj same
    change y.2.1.val = p.2.1.val ∧ y.2.2.1.val + 512*y.2.2.2.val =
      p.2.2.1.val + 512*p.2.2.2.val
    rw [e]
    exact ⟨rfl,rfl⟩
  | ht1 =>
    have e : y.2.2 = p.2.2 := Uniform2752.Reuse.Mask.Addr.suffix.inj same
    change y.2.2.1.val = p.2.2.1.val ∧ y.2.2.2.val = p.2.2.2.val
    rw [e]
    exact ⟨rfl,rfl⟩
  | ht2 =>
    have e : y.2.2.2 = p.2.2.2 := Uniform2752.Reuse.Mask.Addr.top.inj same
    exact ⟨congrArg Fin.val e,rfl⟩

theorem paid_read {y : Place}
    (req : Request LogCap.extra old decoded y n k l o)
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p)
    (replies : ∀ j, h (packet (rowIndex l).val (digit p (rowIndex l))
      (upperDigits p (rowIndex l)) (payload j)) = f j) :
    ReadsRoot l I h o f := by
  intro H t j hit keep lt link
  have fields : OfferWire.FieldsAt t y :=
    OfferWire.fields req.coords (fun q hq => (keep q (fields_safe hq)).trans (req.fields q hq))
  obtain ⟨leaf,tree⟩ := paid_header same
  rw [paid_packet fields (root_limbs hit lt link) l,leaf,tree]
  exact replies _

#print axioms paid_packet
#print axioms paid_header
#print axioms paid_read
end Alias29.U2752.LogHeap.Logical.Upper
end
