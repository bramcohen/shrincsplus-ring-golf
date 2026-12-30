import SignLogCapChildVisitPackets2752

/-! See docs/reduction/SignLogCapChildVisitPackets2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignerLog.Scan.TargetStages (SearchStart OfferBase)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (quarterValue)
open Signer.MenuChain (Triple load)
open Signer.MenuMiss (row nonce header degree)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s u v : MachineState} {o b e n : Nat}
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogCap.OwnerStart (Start)
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerStart install_above decode_above)
open Attached.Route (height)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {p : Place} {z tr boot : MachineState} {sa : Salt} {a : BitVec 256}
    {target : Nat} {mark : Mark} {fs : History Place}

theorem normalizedHigh (high : Menu.High z boot)
    (second : SearchStart h ((ownerStart boot sa a p target).setPC 0x69cc) v) :
    Menu.High z v := by
  refine Menu.High.trans ?_ (Menu.High.of_retry second.ready.retry)
  intro x hx
  change (ownerStart boot sa a p target).getMem x = z.getMem x
  unfold ownerStart
  exact (install_above _ _ _ _ x (by omega)).trans
    ((decode_above _ _ _ _ x (by omega)).trans (high x hx))

theorem normalizedVisits (start : Start z tr g mark fs i j p s u) (high : Menu.High z boot)
    (second : SearchStart (height p) ((ownerStart boot sa a p target).setPC 0x69cc) v)
    (rows : RingMeta.SameRows u v) (offer : OfferBase u v)
    (labels : LabelLanes (height p) u v) : Visits (height p) u v := by
  have hv := normalizedHigh high second
  exact visitsOfSearch start.search second rows offer labels
    (fun x hx => (hv x hx).trans (start.retry.carry.high x hx).symm)

theorem normalizedTips (start : Start z tr g mark fs i j p s u) (high : Menu.High z boot)
    (second : SearchStart (height p) ((ownerStart boot sa a p target).setPC 0x69cc) v)
    (rows : RingMeta.SameRows u v) (offer : OfferBase u v)
    (labels : LabelLanes (height p) u v) :
    (∀ j, (height p).count ≤ j → j < 2*(height p).count →
      ∀ k, k < (childLayout (height p)).cap j →
        tipQuery (height p) g v j k = tipQuery (height p) g u j k) ∧
    (∀ j x, joinQuery (height p) v j x = joinQuery (height p) u j x) ∧
    (TipUnique (height p) g u ↔ TipUnique (height p) g v) ∧
    (DistinctPairs (height p) g u ↔ DistinctPairs (height p) g v) := by
  have visit := normalizedVisits start high second rows offer labels
  obtain ⟨_,pc,_,_,_,ready,steps⟩ := start.installed
  have f := ready.frames (v := fun _ _ => decodeLabel 0) pc steps
  exact ⟨fun j lo hi k hk => visit.tip g hi (hk.trans_le (tipLimit f lo hi)),
    visit.join,visit.transfer g f,visit.distinct g f⟩

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
