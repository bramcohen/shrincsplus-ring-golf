import R9aPaymentOwner2752

/-! See docs/reduction/R9aPaymentTransitions2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt Ring)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tree old d u s t v T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.History (im)
open LogCap (CallerExit OwnerFrame)
variable {J : MachineState → Prop} {O : Tree → MachineState → Prop}
    {R x y : MachineState} {b : Tree}

open Signer.Scan.Stores.OwnerOffer.Callback (status)

theorem ticksPath {n : ℕ} (run : Ticks im h v n s) : Arrived s h v := by
  induction run with
  | done => exact .next rfl
  | step op step _ ih => exact .steps (.step op step (.refl _)) ih
  | hash call _ ih => exact .hash call ih

theorem positiveArrival (run : Arrived s h v) (ne : s.pc ≠ v.pc) : Positive h im s v := by
  obtain ⟨n,fuel⟩ := Ticks.of_path run
  cases fuel with
  | done => exact False.elim (ne rfl)
  | step op st tail => exact .inl ⟨_,_,op,st,ticksPath tail⟩
  | hash op tail => exact .inr ⟨_,op,ticksPath tail⟩

def Terminal (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : ℕ) (p : Place) (b : Tree) (v : MachineState) : Prop :=
  LogCap.OwnerPass.Ready b v ∧ OwnerFrame z tree h mark fs i j p v ∧
    status v (h (query v)) = 1

theorem ownerLink (b : Tree) :
    ∃ r : Row, failedStage r = .owner ∧ b.link = r.caller := by
  cases b with
  | four => exact ⟨.owner4,rfl,rfl⟩
  | five => exact ⟨.owner5,rfl,rfl⟩
  | six => exact ⟨.owner6,rfl,rfl⟩

theorem selectedStatus (done : Done b v y (h (query v))) (hit : y.getReg .x10 = 1) :
    status v (h (query v)) = 1 := by
  cases done.exit with
  | stop _ e => exact False.elim (absurd (hit.symm.trans e.2) (by decide))
  | last _ _ e => exact False.elim (absurd (hit.symm.trans e.2) (by decide))
  | resume _ _ e => exact False.elim (absurd (hit.symm.trans e.src) (by decide))
  | veto yes _ _ => exact yes
  | select yes _ _ _ => exact yes

theorem Terminal.noResume (atOffer : Terminal z tree h mark fs i j p b v)
    (cb : CallbackAt h b v y) (back : Resume b v y) : False := by
  have hit := atOffer.2.2
  cases cb.2.exit with
  | stop no _ => exact absurd (hit.symm.trans no) (by decide)
  | last no _ _ => exact absurd (hit.symm.trans no) (by decide)
  | resume no _ _ => exact absurd (hit.symm.trans no) (by decide)
  | veto _ _ e => exact absurd (back.src.symm.trans e.2) (by decide)
  | select _ _ e _ => exact absurd (back.src.symm.trans e.2) (by decide)

theorem ringExit (r : Row) : (0x69cc : Word) ≠ r.caller := by cases r <;> decide

theorem ringOffer (b : Tree) : (0x69cc : Word) ≠ b.base := by cases b <;> decide

theorem atRing (pc : R.pc = 0x69cc)
    (path : Arrived R h v)
    (out : CallerExit z tree h mark fs i j p v ∨ ∃ b, Terminal z tree h mark fs i j p b v) :
    Transitions z tree h mark fs i j p R T (fun x => x = R)
      (Terminal z tree h mark fs i j p) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x _ eq _
    subst x
    refine ⟨v,positiveArrival path ?_,out⟩
    rw [pc]
    rcases out with ⟨r,_,atPC,_⟩ | ⟨l,ready,_⟩
    · rw [atPC]
      exact ringExit r
    · rw [ready.pc]
      exact ringOffer l
  · intro l w a
    exact ⟨a.1,a.2.1,ownerLink l⟩
  · intro l w t a cb back
    exact False.elim (a.noResume cb back)

end Alias29.U2752.SignerLog.CapIssue.Payment
