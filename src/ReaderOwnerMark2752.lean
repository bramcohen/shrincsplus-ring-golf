import ReaderOwnerChain2752
import SignOwnerFields

/-! See ReaderOwnerChain2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Signer.MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem limbs (x y z : Word) :
    Verifier.Unpack.node (z ++ (y ++ x)).toNat = ⟨x,y,z⟩ := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (y ++ x).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt x.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,Verifier.Unpack.node]
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem markLoad (s : MachineState) (p : Word) :
    Verifier.Unpack.node (OwnerCodec.bytes (Reveal.Opening.record s p)).toNat =
      nodeOf (load s (p+24)) := by
  unfold OwnerCodec.bytes
  rw [limbs]
  simp only [Reveal.Opening.record,nodeOf,load,BitVec.add_assoc]
  <;> rfl

#print axioms limbs
#print axioms markLoad
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
