import ReaderWriterReceipt2752
import ReaderVerifierRelease2752

/-! The buffer equivalence of R9aFields2752. -/
namespace Alias29.U2752.SignerLog.CapIssue.Writer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Signer.Scan.PathWire.Selected (Offer Tail)
open Signer.Scan.PathWire (observed)
open SignerLog.History (im)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Fields same_bytes)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z s y T : MachineState} {h : Hash} {k : Fin 4} {r : ℕ} {sa : Salt}

noncomputable def returned (T : MachineState) : Option (Bytes 2752) :=
  some (readOutput sub.sizes sub.layout .sign T)

theorem all_paths (run : Arrived z h T) (halt : Issued.Halt im T)
    (atY : Arrived z h y) (f : Offer s y k r h sa)
    {q : Signer.Scan.OwnerCodec.Path k} (hq : Tail k r (observed k r s) y q) :
    returned T = some (Wire.pack (f.ok.head.attach q)) := by
  obtain ⟨p,hp,_,out,_⟩ := from_offer run halt atY f
  have eq : p = q := by
    funext j
    exact Fin.ext ((hp j).symm.trans (hq j))
  subst p
  exact congrArg some out

theorem fields_iff (run : Arrived z h T) (halt : Issued.Halt im T)
    (atY : Arrived z h y) (f : Offer s y k r h sa) (payload : Option (Bytes 2752)) :
    (∀ path, Tail k r (observed k r s) y path →
      ∃ v : Wire.Sig2752 k, payload = some (Wire.pack v) ∧
        Fields v (f.ok.head.attach path)) ↔ payload = returned T := by
  constructor
  · intro all
    obtain ⟨p,hp,_,out,_⟩ := from_offer run halt atY f
    obtain ⟨v,reply,eq⟩ := all p hp
    rw [reply,same_bytes eq,returned,out]
  · intro eq p hp
    refine ⟨f.ok.head.attach p,eq.trans (all_paths run halt atY f hp),?_⟩
    constructor <;> intros <;> rfl

#print axioms all_paths
#print axioms fields_iff
end Alias29.U2752.SignerLog.CapIssue.Writer
