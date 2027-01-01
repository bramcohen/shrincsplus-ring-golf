import SignLogCapChildNamedLanes2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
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

theorem ringWords (hdr tag : Word) (a : Represents l x) (b : Represents r y) :
    packed (packet hdr tag l r) =
    hdr.toNat + tag.toNat*2^64 + y.val*2^254 + x.val*2^383 := by
  have sm := a.high
  simp only [packed,packet,show (0 : Word).toNat = 0 from rfl]
  rw [mixed _ _ _ b.high,lane62,lane63,lane63,shift62,Nat.mod_eq_of_lt sm]
  unfold Represents at a b
  omega

theorem ringHeader (hp : (s.getMem 4320).toNat = Keys.pos p) :
    (Signer.MenuMiss.header s).toNat = 231 + (Uniform2752.GiveUp.LogRows.Orders.OwnerModel.position p).val * 2^8 := by
  have bound : (s.getMem 4320).toNat < 2^40 := by rw [hp]; exact (Uniform2752.GiveUp.LogRows.Orders.OwnerModel.position p).isLt
  rw [Signer.MenuMiss.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),show (231#64).toNat = 231 from rfl,
    Nat.or_comm,nat_lor_eq_add_of_shift (by decide : 231 < 2^8),hp]
  rfl

def serialNo (row : Fin 2) (site : Fin 256) (d : Fin 8) (n : Fin 5) :=
  (d.val+1)*256 + site.val*2^14 + row.val*2^26 + n.val*2^32

theorem ringPacked (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d : Fin 8) (n : Fin 5) (tag : Word)
    (eq : tag.toNat = serialNo row site d n) (a : Represents l x) (b : Represents r y) :
    packed (packet (Signer.MenuMiss.header s) tag l r) = (Atom.ring row site d n x y).code p := by
  rw [ringWords _ _ a b,ringHeader hp,eq]
  rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
