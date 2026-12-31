import SignLogSelectedCuts2752
import SignLogCapIssueSelected2752

/-! Selected continuation for owner_search. See SignLogCapBridge2752. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer)
open Alias29.U2752.Verifier.Reference.Selected (Producer selected)
open Alias29.U2752.Verifier.Descriptors (profileIndex)
open Uniform2752.Digest (Accepted)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def SelectedAt (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (n : ℕ)
    (y : MachineState) : Prop :=
  ∃ (a : Accepted) (s : MachineState) (r : ℕ)
    (g : Offer s y (profileIndex a) r h (salt z h n)),
    h (msg (salt z h n).val m) = a.val ∧ Producer (a := a) g pk

theorem selected_path {z T : MachineState} {h : Hash} {m : Message} {pk : PublicKey} {n : ℕ} :
    ∀ y, SelectedAt z h m pk n y → Arrived y h T →
      Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y := by
  rintro y ⟨a,s,r,g,reply,prod⟩ _
  obtain ⟨w,typed,lo,hi,pad,ok⟩ := selected (a := a) g reply prod
  exact selected_result (sig := w) typed lo hi pad ok

#print axioms selected_path
end Alias29.U2752.SignerLog.CapIssue
