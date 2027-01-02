import SignLogCapIssueLoop2752

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Signer.IssueWire (wire accepts)
open SignerLog.History (im)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def Suffix (h : Hash) (m : Message) (pk : PublicKey) (buf : Bytes 2752) (a : BitVec 256) :=
  ∀ s, SaltReader.Done Verifier.image (initialState images2752 .verify (m,pk,buf)) s
    (SaltReader.code 0 64 64 28) (wire.salt buf) →
    VerifyDigest.Post (m,pk,buf) s a (VerifyDigest.after s a) →
    Issued.Path h Verifier.image False (Issued.Halt Verifier.image) (VerifyDigest.after s a)

variable {h : Hash} {m : Message} {pk : PublicKey} {a : BitVec 256} {r : Salt}

theorem accept_output {buf : Bytes 2752} (same : wire.salt buf = r)
    (tail : Suffix h m pk buf a) :
    accepts h m pk (r,Signer.IssueWire.layout.payload buf) a := by
  subst r
  have rebuilt : wire.pack (wire.salt buf,Signer.IssueWire.layout.payload buf) = buf :=
    Signer.IssueWire.layout.rebuild buf
  unfold accepts
  rw [rebuilt]
  have front : CodeAt Verifier.image 4096#64
      (SaltReader.code 0 64 64 28 ++ VerifyDigest.code) :=
    CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl
  let input : ShrincsGolf.Input size .verify := (m,pk,buf)
  obtain ⟨s,run,code⟩ := SaltReader.initial Keygen.Image2752.image (images2752.image .sign)
    input Verifier.valid.1 front (by decide) (by decide) (by decide)
  have mem := run.mem
  have start : VerifyDigest.Ready Verifier.image input (wire.salt buf) s :=
    VerifyDigest.Ready.of_initial Keygen.Image2752.image (images2752.image .sign) input
      Verifier.valid.1 code ⟨run.lo,run.hi⟩ (fun p _ _ => by rw [MachineState.getMem,mem]; rfl)
  exact .steps (run.steps.trans start.call.prep)
    (.next ⟨start.call.atHash,tail s run (start.post a)⟩)

theorem output {u : MachineState} (halt : Issued.Halt im u)
    (same : wire.salt (readOutput sub.sizes sub.layout .sign u) = r)
    (tail : Suffix h m pk (readOutput sub.sizes sub.layout .sign u) a) :
    Issued.Issue sub wire (accepts h m pk) r a u := by
  let buf := readOutput sub.sizes sub.layout .sign u
  refine ⟨halt,(r,Signer.IssueWire.layout.payload buf),accept_output same tail,?_⟩
  subst r
  exact (Signer.IssueWire.layout.rebuild buf).symm

end Alias29.U2752.SignerLog.CapIssue
