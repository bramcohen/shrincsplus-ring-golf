import SignLogCapIssueTyped2752

/-! The salt of the typed signature at the owner return: field 0 is the salt triple
at 0x70000, untouched by the path and opening replacements, so the decoded salt words
there identify `sig.salt` (docs/reduction/SignLogCapIssueTrace2752.md, O5). The three
word equations are the fields of `SaltWords sa s` (SignLogOwnerSalt2752), taken
separately to keep the import small. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 24000

variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {sa : Salt}

/-- `SaltWords.value` of SignLogOwnerIsolated2752, restated on a smaller import. -/
theorem salt_triple (lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)) (pad : s.getMem 0x70010 = 0) :
    (Signer.PackValue.triple s.mem 0).toNat = sa.val := by
  change (s.getMem 0x70010 ++ (s.getMem 0x70008 ++ s.getMem 0x70000)).toNat = _
  rw [pad,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70008 ++ s.getMem 0x70000).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (s.getMem 0x70000).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl,
    lo,hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have small := ZMod.val_lt sa
  omega

theorem field_zero (l : OwnerPath.Height) (r : ℕ) (p : Lower.Pairs) :
    (OwnerCodec.fields l r p s).headD 0 = (Signer.PackValue.triple s.mem 0).toNat := by
  unfold OwnerCodec.fields
  rw [show List.range 180 = 0 :: (List.range 179).map Nat.succ from List.range_succ_eq_map (n := 179),
    List.map_cons, List.headD_cons]
  simp [OwnerCodec.replacement, OwnerCodec.pathField]

theorem TypedSig.salt (typed : TypedSig s k sig)
    (lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)) (pad : s.getMem 0x70010 = 0) :
    sig.salt.val = sa.val := by
  obtain ⟨l,r,n,p,_,_,_,_,eq⟩ := typed
  have head : (OwnerCodec.fields l r p s).headD 0 = (Wire.fields sig).headD 0 := by rw [eq]
  rw [field_zero] at head
  exact head.symm.trans (salt_triple lo hi pad)

#print axioms salt_triple
#print axioms field_zero
#print axioms TypedSig.salt
end Alias29.U2752.SignerLog.CapIssue
