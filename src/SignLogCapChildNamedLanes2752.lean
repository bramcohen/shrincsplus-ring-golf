import SignLogCapChildNamedPack2752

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

theorem shift62 (x : Word) : (x <<< (62:Nat)).toNat = x.toNat%4*2^62 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem shift63 (x : Word) : (x <<< (63:Nat)).toNat = x.toNat%2*2^63 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem lane62 (x y : Word) :
    ((x >>> (2:Nat)) ||| (y <<< (62:Nat))).toNat = x.toNat/4 + y.toNat%4*2^62 := by
  have lo : x.toNat/4 < 2^62 := by have := x.isLt; omega
  rw [BitVec.toNat_or,shift62,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift lo,Nat.shiftLeft_eq]

theorem lane63 (x y : Word) :
    ((x >>> (1:Nat)) ||| (y <<< (63:Nat))).toNat = x.toNat/2 + y.toNat%2*2^63 := by
  have lo : x.toNat/2 < 2^63 := by have := x.isLt; omega
  rw [BitVec.toNat_or,shift63,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift lo,Nat.shiftLeft_eq]

theorem mixed (x y z : Word) (small : y.toNat < 2) :
    ((x >>> (2:Nat)) ||| (y <<< (62:Nat)) ||| (z <<< (63:Nat))).toNat =
      x.toNat/4 + y.toNat*2^62 + z.toNat%2*2^63 := by
  have lo : x.toNat/4 + y.toNat*2^62 < 2^63 := by have := x.isLt; omega
  rw [BitVec.toNat_or,lane62,shift63,Nat.mod_eq_of_lt (show y.toNat < 4 by omega),
    ← Nat.shiftLeft_eq (z.toNat%2),nat_lor_eq_add_of_shift lo,Nat.shiftLeft_eq]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
