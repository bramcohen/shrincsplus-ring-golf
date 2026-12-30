import SignLogCapIssueSuffix2752
import WirePackSalt

/-! Use the actual first field of the winning pack. See SignLogCapIssueRows2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Signer.IssueWire (wire)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {buf : Bytes 2752} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem salt_of_field (data : Wire.pack sig = buf)
    (field : sig.salt.val = (salt z h n).val) : wire.salt buf = salt z h n := by
  subst buf
  apply ZMod.val_injective
  exact (Wire.pack_salt sig).trans field

theorem packed_output (loaded : Uniform2752.Loop.Loaded z m) (hn : n < 2^25)
    (data : Wire.pack sig = buf) (field : sig.salt.val = (salt z h n).val)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    wire.salt buf = salt z h n ∧ Suffix h m pk buf (h (SaltWire.index z h (2^25-(n+1)))) := by
  subst buf
  have same := salt_of_field (sig := sig) rfl field
  exact ⟨same,suffix_of_salt hn loaded same ok⟩

#print axioms salt_of_field
#print axioms packed_output
end Alias29.U2752.SignerLog.CapIssue
