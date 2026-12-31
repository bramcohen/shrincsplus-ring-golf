import SignLogCapChildFilter2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Which lists are being executed". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip (w)
open Signer.Scan.Stores.OwnerOffer (Entry)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false

variable {H m z : Nat} {t : MachineState} {a : BitVec 256} {x : RowLabel} {p : Word}

theorem tipStoredTag (valid : Entry (w z))
    (tag : Signer.OwnerTip.read t (z+24) = x.val % 256) :
    (TopSeek.label t (w z)).toNat = x.val % 256 := by
  rw [TopSeek.label,TopSeek.word_eq_getWord32 valid.2.2,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide)]
  unfold Signer.OwnerTip.read at tag
  rw [w,BitVec.ofNat_add] at tag
  exact tag

theorem joinStoredTag (height : H = 4 ∨ H = 5 ∨ H = 6) (hm : m ∈ mods H)
    (tag : (extractWord32 (t.getMem (p+24)) 0).toNat = a.toNat % 2^120 % m)
    (value : decoded a = x) : (TopSeek.label t p).toNat = x.val % m := by
  change ((extractWord32 (t.getMem (p+24)) 0).zeroExtend 64).toNat = _
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),tag,← value,tag_low height hm,
    Nat.mod_mod_of_dvd _ (modulus_dvd height hm),
    Nat.mod_mod_of_dvd _ (dvd_trans (modulus_dvd height hm) (by decide : 2^64 ∣ 2^120))]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
