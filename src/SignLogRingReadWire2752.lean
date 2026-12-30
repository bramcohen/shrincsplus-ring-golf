import SignLogRingReadResult2752
import SignLogRetainedFields2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open Signer.PackValue (addr triple)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem unpack (lo mid hi : Word) :
    Unpack.node (hi ++ (mid ++ lo)).toNat = ⟨lo,mid,hi⟩ := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (mid ++ lo).isLt,
    BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have a := lo.isLt
  have b := mid.isLt
  have c := hi.isLt
  unfold Unpack.node
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem fromWords (a : MachineState) (j : ℕ) :
    Unpack.node (triple a.mem j).toNat = ordinaryNode a (Signer.PackValue.addr j) :=
  unpack _ _ _

variable {x : Paid} {d w z s i a : MachineState}

theorem unchanged (r : Retained x d w z s i) (copy : KeptCopy a s)
    (j : ℕ) (range : j = 1 ∨ 4 ≤ j ∧ j < 48) :
    r.fieldAt j = (triple a.mem j).toNat := by
  have e : ¬ (48 ≤ j ∧ j < 69) := by omega
  rw [Retained.fieldAt,OwnerFinish.input,OwnerFinish.expected,dif_neg e,
    OwnerCodec.replacement,if_neg (show j ≠ 2 by omega),if_neg (show j ≠ 3 by omega),
    if_neg (show j ≠ 138 by omega),if_neg e,copy.inputs.triple _ (by omega)]
  rfl

theorem guard (r : Retained x d w z s i) (copy : KeptCopy a s) :
    Unpack.node r.wire.guard.val = ordinaryNode a 0x70018 := by
  change Unpack.node (r.fieldAt 1) = _
  rw [unchanged r copy 1 (.inl rfl),fromWords]
  rfl

theorem mark (r : Retained x d w z s i) (copy : KeptCopy a s)
    (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 45) :
    (RingWalk.fields r.a r.wire).mark j = ordinaryNode a (Row2.dst .siblings (j-2)) := by
  have p : Signer.PackValue.addr (2+j) = Row2.dst .siblings (j-2) := by
    rw [Signer.PackValue.addr,Row2.dst,Row2.word]
    congr 1
    omega
  simp only [RingWalk.fields,dif_pos (show j < 131 by omega),r.markField]
  rw [unchanged r copy _ (.inr (by omega)),fromWords,p]

#print axioms unpack
#print axioms fromWords
#print axioms unchanged
#print axioms guard
#print axioms mark
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
