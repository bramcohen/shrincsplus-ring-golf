import SignLogCapChildRealPackets2752
import SignLogCapChildMark2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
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
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (MarkBound replyMark chain)
open Signer.MenuChain (Triple walk absorb unpack)

theorem replyHigh (a : Ans) : (unpack a).hi.toNat < 2 := by
  have bound := replyMark a
  unfold MarkBound at bound
  have lo := Nat.zero_le (unpack a).lo.toNat
  have mid := Nat.zero_le (unpack a).mid.toNat
  omega

theorem endpointHigh (g : Hash) (hdr : Word) (base d n : Nat) (x : Triple)
    (small : x.hi.toNat < 2) : (walk g hdr base d n x).1.hi.toNat < 2 := by
  induction n generalizing x with
  | zero => exact small
  | succ n ih =>
    rw [walk]
    exact ih _ (replyHigh _)

theorem chainHigh (g : Hash) (hdr : Word) (base d n : Nat) (x y : Triple) :
    (chain g hdr base d n x y).1.hi.toNat < 2 :=
  endpointHigh _ _ _ _ _ _ (replyHigh _)

theorem halfHigh (g : Hash) (t : MachineState) (o b k : Nat) :
    (halfValue g t o b k).1.hi.toNat < 2 :=
  chainHigh _ _ _ _ _ _ _

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
