import ReaderOwnerRing2752
import SignLogCapChildPacket2752
import SignLogCapChildJoin2752

/-! Physical tip and child queries. See ReaderOwnerPackets2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipWords joinWords joinHeader joinValue decoded)
open Alias29.U2752.Signer.MenuChain (Triple)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option exponentiation.threshold 640
set_option maxHeartbeats 2400000

variable {p : Place} {f : Hash} {a : Atom → Ans} {s : MachineState}
    {l r : Triple} {x y : Endpoint}

theorem tipHeader (left : Represents l x) (right : Represents r y) :
    ((l.hi <<< (40 : ℕ)) ||| (r.hi <<< (41 : ℕ)) ||| 1280).toNat =
      1280 + x.val / 2^128 * 2^40 + y.val / 2^128 * 2^41 := by
  have hl := left.parts
  have hr := right.parts
  have small : ((1280 : Word) ||| l.hi <<< (40 : ℕ)).toNat =
      1280 + l.hi.toNat * 2^40 := by
    rw [addShift 1280 l.hi 40 (by decide) (by decide),
      Nat.mod_eq_of_lt (show l.hi.toNat < 2^(64-40) by omega)] <;> rfl
  rw [BitVec.or_comm,← BitVec.or_assoc,addShift (1280 ||| l.hi <<< (40 : ℕ)) r.hi 41 (by decide) (by omega),small]
  omega

theorem tipPosition (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p) (j : Fin 64) :
    (s.getMem 4320 ||| BitVec.ofNat 64 j.val <<< (48 : ℕ)).toNat =
      Alias29.U2752.SignerLog.Keys.pos p + j.val * 2^48 := by
  have := Alias29.U2752.SignerLog.Keys.pos_lt p
  have := j.isLt
  rw [addShift (s.getMem 4320) (BitVec.ofNat 64 j.val) 48 (by decide) (by omega),BitVec.toNat_ofNat,pos]
  omega

theorem tipRead (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (j : Fin 64) (left : Represents l x) (right : Represents r y) :
    decoded (f (mkQuery 1 le_rfl (tipWords (s.getMem 4320) (BitVec.ofNat 64 j.val) l r))) =
      labelDec (a (.tip j x y)) := by
  have eq : eight (tipWords (s.getMem 4320) (BitVec.ofNat 64 j.val) l r) =
      (Atom.tip j x y).code p := by
    have hl := left.parts
    have hr := right.parts
    simp only [eight,tipWords,tipHeader left right,tipPosition pos j,BitVec.toNat_zero,
      Atom.code,Uniform2754.Calls.Wire.Root.packet,Uniform2754.Calls.Wire.hi,Uniform2754.Calls.Wire.lo,Uniform2754.Calls.Wire.widen,position]
    omega
  rw [queryOfEight _ _ _ eq,read _] <;> rfl

theorem mergeRead (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Keys.pos p)
    (u v : Label) {H d i : ℕ} {h : Fin 5} {j : Fin 32}
    (height : H-1-d = h.val) (index : i-2^d = j.val) :
    joinValue f (joinHeader H d i) (s.getMem 4320) (u,v) =
      labelDec (a (.merge h j u v)) := by
  have eq : eight (joinWords (joinHeader H d i) (s.getMem 4320) (u,v)) =
      (Atom.merge h j u v).code p := by
    have := u.isLt
    have := v.isLt
    have := h.isLt
    have := j.isLt
    simp only [eight,joinWords,joinHeader,height,index,BitVec.toNat_ofNat,BitVec.toNat_zero,
      pos,Atom.code,Uniform2754.Calls.Wire.upper,Uniform2754.Calls.Wire.header,Uniform2754.Calls.Wire.second,Uniform2754.Calls.Wire.hi,Uniform2754.Calls.Wire.lo,widen,position]
    omega
  rw [joinValue,queryOfEight _ _ _ eq,read _] <;> rfl

#print axioms tipHeader
#print axioms tipPosition
#print axioms tipRead
#print axioms mergeRead
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
