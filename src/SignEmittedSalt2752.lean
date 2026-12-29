import SignOwnerEmitted

/-! Field zero comes from the two scan words already present before
the final owner callback. Its 92-bit bound makes any higher padding
immaterial to the equality. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (profile)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

variable {s d old v entry : MachineState} {p : Place} {a : BitVec 256} {h : Hash}
  {f : Records p a old d s} {sig : Wire.Sig2752 (profile p)} {c n k : Nat}

private theorem first (f : Records p a old d s) (h : Hash) :
    (f.emittedFields h).getD 0 0 = (PackValue.triple s.mem 0).toNat := by
  rw [emittedFields,List.ofFn_succ,List.cons_append]
  rfl

theorem Emitted.field_zero (out : f.Emitted h sig v c) :
    sig.salt.val = (PackValue.triple s.mem 0).toNat := by
  have x := congrArg (fun ls : List Nat => ls.getD 0 0) out.fields
  exact x.trans (first f h)

private theorem limbs (low high pad : Word) (r : SaltWire.Salt)
    (lo : low = BitVec.ofNat 64 r.val) (hi : high = BitVec.ofNat 64 (r.val / 2^64))
    (bound : (pad ++ (high ++ low)).toNat < 2^92) :
    (pad ++ (high ++ low)).toNat = r.val := by
  have small : r.val < 2^92 := ZMod.val_lt r
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (high ++ low).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,lo,hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at bound ⊢
  omega

theorem Emitted.nonce (out : f.Emitted h sig v c) {r : SaltWire.Salt}
    (lo : s.getMem 0x70000 = BitVec.ofNat 64 r.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (r.val / 2^64)) :
    (sig.salt.val : SaltWire.Salt) = r := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt sig.salt.isLt,out.field_zero]
  apply limbs _ _ _ r lo hi
  exact out.field_zero ▸ sig.salt.isLt

theorem Emitted.scan_nonce (out : f.Emitted h sig v c)
    (hit : AttachedEntry entry h old d n k a p)
    (lo : s.getMem 0x70000 = d.getMem 0x70000)
    (hi : s.getMem 0x70008 = d.getMem 0x70008) :
    (sig.salt.val : SaltWire.Salt) = Loop.nonce (Loop.baseOf entry h) (2^25) n :=
  out.nonce (lo.trans hit.salt.1) (hi.trans hit.salt.2)

#print axioms Emitted.field_zero
#print axioms Emitted.nonce
#print axioms Emitted.scan_nonce
end Alias29.U2752.Signer.Scan.Attached.Route.Records
