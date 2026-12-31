import SignLogCapChildNamedPack2752
import SignLogCapChildRingWords2752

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

theorem unpacked (a : Ans) : Represents (Signer.MenuChain.unpack a) (menuDec a) := by
  let q : Word := BitVec.ofNat 64 ((a.extractLsb' 128 64).toNat % 131)
  let y := a.extractLsb' 64 64
  have qval : q.toNat = (a.extractLsb' 128 64).toNat % 131 := by
    unfold q
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have mid : ((((y <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))).toNat =
      y.toNat % 2^57 + q.toNat%128 * 2^57 := by
    rw [BitVec.toNat_or,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,show q.toNat * 2^57 % 2^64 = q.toNat % 128 * 2^57 by omega,
      ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]
    rw [Nat.shiftLeft_eq]
  change (a.extractLsb' 0 64).toNat +
    ((((y <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))).toNat * 2^64 +
    (q >>> (7 : Nat)).toNat * 2^128 = a.toNat % 2^121 +
      (a.extractLsb' 128 64).toNat % 131 * 2^121
  rw [mid,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,qval]
  unfold y
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
