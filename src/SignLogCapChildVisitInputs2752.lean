import SignLogRingBytes2752
import SignLogCapChildTipDistinct2752
import SignLogCapChildEntryPrepared2752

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

def LabelLanes (h : Height) (u v : MachineState) : Prop :=
  ∀ i, i < 8*h.count → ∀ k, Row2.Lane k →
    v.getMem (Row2.dst .labels i+k) = u.getMem (Row2.dst .labels i+k)

structure Visits (h : Height) (u v : MachineState) : Prop where
  pos : v.getMem 4320 = u.getMem 4320
  degrees : ∀ j, j < 2 → degree v j = degree u j
  high : Menu.High u v
  labels : LabelLanes h u v
  table : Menu.Table u

theorem degreeByte (u : MachineState) (j : Nat) (small : j < 2) :
    degree u j = (u.getByte (RingMeta.digitAt j)).toNat := by
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> rfl

theorem visitsOfSearch (a : SearchStart h s u) (b : SearchStart h t v)
    (rows : RingMeta.SameRows u v) (offer : OfferBase u v)
    (labels : LabelLanes h u v) (high : Menu.High u v) : Visits h u v := by
  refine ⟨offer.pos,?_,high,labels,a.ready.parameters.table⟩
  intro j hj
  have lt : j < 46 := by omega
  have eq := rows j lt 6 (by decide)
  rw [a.ready.digit j lt,b.ready.digit j lt] at eq
  rw [degreeByte v j hj,degreeByte u j hj,eq]

theorem Visits.selected (a : Visits h u v) (lt : n < 616) (side : b < 2) :
    selectByte v n b = selectByte u n b := by
  rw [selectByte,selectByte,MachineState.getByte,MachineState.getByte,a.high]
  rw [alignToDword_toNat,Signer.OwnerTip.w,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Visits.key (a : Visits h u v) (lt : n < 616) (side : b < 2) :
    selectByte u n b < 25 := by
  rw [selectByte,Nat.add_assoc]
  exact a.table.1 (2*n+b) (by omega)

theorem Visits.nonceEq (a : Visits h u v) (lt : k < 25) (side : e < 2) :
    nonce v k e = nonce u k e := by
  rw [nonce,nonce,MachineState.getByte,MachineState.getByte,a.high]
  rw [alignToDword_toNat,Signer.MenuMiss.table,Signer.MenuMiss.w,Signer.MenuMiss.w,
    BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  omega

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
