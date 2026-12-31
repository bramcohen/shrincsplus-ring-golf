import SignLogCapChildVisitLabels2752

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

theorem Visits.join (a : Visits h u v) (j : Nat) (x : RowLabel × RowLabel) :
    joinQuery h v j x = joinQuery h u j x := by
  rw [joinQuery,joinQuery,a.pos]

theorem Visits.tip (a : Visits h u v) (g : Hash) (hi : j < 2*h.count) (lt : k < 616) :
    tipQuery h g v j k = tipQuery h g u j k := by
  change finalPacket (v.getMem 4320) (BitVec.ofNat 64 (j-h.count)) (halves h g v j k) =
    finalPacket (u.getMem 4320) (BitVec.ofNat 64 (j-h.count)) (halves h g u j k)
  rw [a.pos,a.halvesEq g (by omega : j-h.count < h.count) lt]

theorem Visits.onLeaf (a : Visits h u v) (g : Hash)
    {c : Nat → Nat} {vals : Nat → Nat → RowLabel} (f : Frames h u c vals)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    (fun k : Fin ((childLayout h).cap j) => tipQuery h g v j k.val) =
    (fun k : Fin ((childLayout h).cap j) => tipQuery h g u j k.val) := by
  funext k
  exact a.tip g hi (k.isLt.trans_le (tipLimit f leaf hi))

theorem Visits.transfer (a : Visits h u v) (g : Hash)
    {c : Nat → Nat} {vals : Nat → Nat → RowLabel} (f : Frames h u c vals) :
    TipUnique h g u ↔ TipUnique h g v := by
  constructor
  · intro unique j low high
    rw [a.onLeaf g f low high]
    exact unique j low high
  · intro unique j low high
    rw [← a.onLeaf g f low high]
    exact unique j low high

theorem Visits.distinct (a : Visits h u v) (g : Hash)
    {c : Nat → Nat} {vals : Nat → Nat → RowLabel} (f : Frames h u c vals) :
    DistinctPairs h g u ↔ DistinctPairs h g v := by
  rw [← tipUnique_iff,← tipUnique_iff]
  exact a.transfer g f

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
