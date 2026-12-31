import SignLogCapChildNamedLanes2752

/-! See docs/reduction/SignLogCapChildQuarterLoad2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Signer.MenuChain (packet)

def payload (l r : Triple) := packed (packet 0 0 l r)

theorem payload_lt (l r : Triple) : payload l r < 2^512 := by
  rw [payload,← numberOf]
  exact (packWords 8 (packet 0 0 l r)).isLt

theorem payload_aligned (l r : Triple) : payload l r % 2^254 = 0 := by
  simp only [payload,packed,packet,show (0 : Word).toNat = 0 from rfl,shift62]
  omega

def fields (l r : Triple) : Endpoint × Endpoint :=
  (⟨payload l r / 2^383,by have := payload_lt l r; omega⟩,
   ⟨payload l r / 2^254 % 2^129,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

theorem payload_split (l r : Triple) :
    payload l r = (fields l r).2.val * 2^254 + (fields l r).1.val * 2^383 := by
  have := payload_aligned l r
  simp only [fields]
  omega

theorem payload_words (hdr tag : Word) (l r : Triple) :
    packed (packet hdr tag l r) = hdr.toNat + tag.toNat*2^64 + payload l r := by
  simp only [packed,payload,packet,show (0 : Word).toNat = 0 from rfl]
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
