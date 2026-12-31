import SignLogCapChildNamedPack2752
import SignLogCapChildTipEncoding2752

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

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipWords)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (tagNat finalPacket)
open ShrincsGolfCandidate.S2795.Wire (query_word)

theorem Represents.parts (a : Represents l x) :
    (Wire.hi x).val = l.hi.toNat ∧ (Wire.lo x).val = l.lo.toNat + l.mid.toNat*2^64 := by
  have := l.lo.isLt
  have := l.mid.isLt
  unfold Represents at a
  change x.val / 2^128 = _ ∧ x.val % 2^128 = _
  omega

theorem positionOwner (p : Place) (pos : Word) (hp : pos.toNat = Keys.pos p) (j : Fin 64) :
    (pos ||| (BitVec.ofNat 64 j.val <<< (48 : Nat))).toNat = (Uniform2752.GiveUp.LogRows.Orders.OwnerModel.position p).val + j.val*2^48 := by
  have small : pos.toNat < 2^48 := by
    have bound : Keys.pos p < 2^40 := (Uniform2752.GiveUp.LogRows.Orders.OwnerModel.position p).isLt
    omega
  have := j.isLt
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show j.val <<< 48 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    nat_lor_eq_add_of_shift small,hp]
  rfl

theorem rootPacked (p : Place) (pos : Word) (hp : pos.toNat = Keys.pos p)
    (j : Fin 64) (a : Represents l x) (b : Represents r y) :
    packed (tipWords pos (BitVec.ofNat 64 j.val) l r) = (Atom.tip j x y).code p := by
  have tag := tagNat pos (BitVec.ofNat 64 j.val) (x := (l,r)) ⟨a.high,b.high⟩
  rw [finalPacket,query_word 1 (by decide) _ (by decide)] at tag
  unfold packed
  rw [tag,Atom.code,Wire.Root.packet,a.parts.1,b.parts.1,a.parts.2,b.parts.2]
  simp only [tipWords,positionOwner p pos hp j,show (0 : Word).toNat = 0 from rfl,Wire.widen]
  ring

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
