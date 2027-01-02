import SignLogCapIssueRows2752
import SignLogCapIssuePacked2752

/-! The concrete successful paid HALT. See SignLogCapIssueHalt2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.History (im)
open Signer.IssueWire (wire accepts)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

def Result (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (buf : Bytes 2752) : Prop :=
  (∃ y, buf = wire.pack (salt z h n,y)) ∧
    (evalWithAnswerFn h (sub.run .verify (m,pk,buf))).output = some ()

def PaidHalt (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (top : Top) : Prop :=
  ∀ n < 2^25, ∀ k < 15, ∀ tree mark fs s, top tree mark → Arrived z h s →
    ScanAt z tree h mark fs (2^25-(n+1)) (15-(k+1)) s →
    let i := 2^25-(n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark fs a = some p → ∀ u, Paying s u i a p →
      ∀ r c, Steps im (reply s a) r c u → c ≤ 413 →
        ¬ Reaches u h (Cut (Ready z tree h mark) (2^25-n) (15-k)) →
        ∀ t, Arrived u h t → Issued.Halt im t →
          Result z h m pk n (readOutput sub.sizes sub.layout .sign t)

variable {z : MachineState} {h : Hash} {n : ℕ} {m : Message} {pk : PublicKey}
    {buf : Bytes 2752} {top : Top}

theorem Result.of_pack {k : Fin 4} {sig : Wire.Sig2752 k} (data : Wire.pack sig = buf)
    (field : sig.salt.val = (salt z h n).val)
    (ok : (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()) :
    Result z h m pk n buf := by
  subst buf
  have same := salt_of_field (sig := sig) rfl field
  refine ⟨⟨Signer.IssueWire.layout.payload (Wire.pack sig),?_⟩,ok⟩
  rw [← same]
  exact (Signer.IssueWire.layout.rebuild _).symm

theorem Result.salt_eq (out : Result z h m pk n buf) : wire.salt buf = salt z h n := by
  obtain ⟨y,rfl⟩ := out.1
  exact wire.stamped (salt z h n) (salt z h n,y)

theorem PaidHalt.finalOutput (out : PaidHalt z h m pk top)
    (loaded : Uniform2752.Loop.Loaded z m) : FinalOutput z h m pk top := by
  intro n hn k hk tree tag fs s rel past scan i a p sel u pay r c run cap no t reached halt
  have done := out n hn k hk tree tag fs s rel past scan p sel u pay r c run cap no t reached halt
  exact ⟨done.salt_eq,suffix_of_salt hn loaded done.salt_eq done.2⟩

#print axioms Result.of_pack
#print axioms Result.salt_eq
#print axioms PaidHalt.finalOutput
end Alias29.U2752.SignerLog.CapIssue
