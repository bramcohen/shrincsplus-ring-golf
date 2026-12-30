import SignLogCapMenuKey2752
import SignOwnerFields

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.MenuChain (Triple load walk unpack absorb)
open Signer.Scan.OwnerCodec (bytes)
open Signer.Scan.Reveal.Opening (record)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def MarkBound (v : Triple) := v.lo.toNat + v.mid.toNat * 2^64 + v.hi.toNat * 2^128 < 2^121 * 131

theorem replyMark (a : BitVec 256) : MarkBound (unpack a) := by
  let r := (a.extractLsb' 128 64).toNat % 131
  have hr : r < 131 := Nat.mod_lt _ (by decide)
  have val : (Signer.MenuChain.w r).toNat = r := by
    rw [Signer.MenuChain.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have mid : (unpack a).mid.toNat = (a.extractLsb' 64 64).toNat % 2^57 + r%128 * 2^57 := by
    change (((a.extractLsb' 64 64 <<< (7 : Nat)) >>> (7 : Nat)) |||
      (Signer.MenuChain.w r <<< (57 : Nat))).toNat = _
    rw [BitVec.toNat_or,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_shiftLeft,val,
      Nat.shiftLeft_eq,show r * 2^57 % 2^64 = r % 128 * 2^57 by omega,
      ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]
    rw [Nat.shiftLeft_eq]
  have high : (unpack a).hi.toNat = r/128 := by
    change (Signer.MenuChain.w r >>> (7 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight,val,Nat.shiftRight_eq_div_pow]
  unfold MarkBound
  rw [mid,high]
  have := (unpack a).lo.isLt
  omega

theorem walkMark (q : Hash) (hdr : Word) (base d n : Nat) (x : Triple) (small : MarkBound x) :
    MarkBound (walk q hdr base d n x).2 := by
  induction n generalizing x with
  | zero => exact small
  | succ n ih =>
    simp only [walk]
    split
    · exact small
    · exact ih _ (replyMark _)

theorem chainMark (q : Hash) (hdr : Word) (base d n : Nat) (x y : Triple) :
    MarkBound (chain q hdr base d n x y).2 :=
  walkMark _ _ _ _ _ _ (replyMark _)

theorem Key.markBound (key : Key) (q : Hash) (entry : MachineState) :
    MarkBound (key.value q entry).2 := by
  cases key <;> exact chainMark _ _ _ _ _ _ _

theorem CacheOK.mark {q : Hash} {entry s : MachineState} {key : Key}
    (ok : CacheOK q entry s) (act : key.active entry) (live : key.live s) :
    (Signer.Scan.OwnerCodec.bytes (record s key.addr)).toNat < 2^121 * 131 := by
  have small := key.markBound q entry
  rw [← (ok key act live).1.2.1] at small
  unfold MarkBound load at small
  simp only [BitVec.add_assoc,show (24 : Word)+8 = 32 from rfl,
    show (24 : Word)+16 = 40 from rfl] at small
  unfold Signer.Scan.OwnerCodec.bytes record
  rw [BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (BitVec.isLt _),
    BitVec.toNat_append,Nat.or_comm,nat_lor_eq_add_of_shift (BitVec.isLt _)]
  exact small

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
