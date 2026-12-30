import SignLogCapChildVisitInputs2752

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

theorem Visits.loadEq (a : Visits h u v) (hi : i < 8*h.count) :
    load v (Row2.dst .labels i) = load u (Row2.dst .labels i) := by
  have lo := a.labels i hi 0 (by unfold Row2.Lane; simp)
  rw [show Row2.dst .labels i + 0 = Row2.dst .labels i from BitVec.add_zero _] at lo
  rw [load,load,lo,a.labels i hi 8 (by unfold Row2.Lane; simp),
    a.labels i hi 16 (by unfold Row2.Lane; simp)]

theorem quarterPair (o b e : Nat) :
    row o b e = Row2.dst .labels (8*o+4*b+2*e) ∧
      row o b e + 32 = Row2.dst .labels (8*o+4*b+2*e+1) := by
  unfold row Signer.MenuMiss.w Row2.dst Row2.word
  constructor
  · congr 1
    omega
  · rw [show (32 : Word) = BitVec.ofNat 64 32 from rfl,bv_ofNat_add]
    congr 1
    omega

theorem Visits.quarter (a : Visits h u v) (g : Hash) (own : o < h.count) (side : b < 2)
    (part : e < 2) (key : k < 25) :
    quarterValue g v o b e k = quarterValue g u o b e k := by
  obtain ⟨l,r⟩ := quarterPair o b e
  rw [quarterValue,quarterValue,header,header,a.pos,a.degrees 1 (by decide),a.nonceEq key part,
    r,l,a.loadEq (by omega),a.loadEq (by omega)]

theorem Visits.half (a : Visits h u v) (g : Hash) (own : o < h.count) (side : b < 2)
    (key : k < 25) :
    halfValue g v o b k = halfValue g u o b k := by
  rw [halfValue,halfValue,header,header,a.pos,a.degrees 0 (by decide),
    a.quarter g own side (by decide : 0 < 2) key,a.quarter g own side (by decide : 1 < 2) key]

theorem Visits.halvesEq (a : Visits h u v) (g : Hash) (own : j-h.count < h.count)
    (lt : k < 616) : halves h g v j k = halves h g u j k := by
  rw [halves,halves,a.selected lt (by decide : 0 < 2),a.selected lt (by decide : 1 < 2),
    a.half g own (by decide : 0 < 2) (a.key lt (by decide)),
    a.half g own (by decide : 1 < 2) (a.key lt (by decide))]

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
