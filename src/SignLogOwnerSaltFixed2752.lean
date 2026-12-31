import SignLogOwnerSalt2752

/-! The salt bound below 2^92 leaves the high word zero, so
the head comparison needs only the two physical salt data words. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open OwnerFinish (Ranges input)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

theorem salt_pad (x y z : Word) (small : (x ++ (y ++ z)).toNat < 2^92) : x = 0 := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (y ++ z).isLt,
    Nat.shiftLeft_eq] at small
  apply BitVec.eq_of_toNat_eq
  rw [show (0 : Word).toNat = 0 from rfl]
  omega
#print axioms salt_pad

theorem physical_salt {sa : Salt} {s : MachineState} {r : ℕ} {ps : Lower.Pairs} {a : BitVec 256}
    (lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val)
    (hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64))
    (ok : Ranges (input r ps s a)) : SaltWords sa s := by
  have small := ok.salt
  unfold input at small
  rw [OwnerFinish.expected,dif_neg (by omega),OwnerCodec.replacement,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)] at small
  exact ⟨lo,hi,salt_pad (s.getMem 0x70010) (s.getMem 0x70008) (s.getMem 0x70000) small⟩

#print axioms physical_salt
end Alias29.U2752.SignerLog.Scan.TargetStages
