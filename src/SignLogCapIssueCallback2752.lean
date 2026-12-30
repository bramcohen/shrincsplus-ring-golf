import SignLogCapIssueRefused2752
import SignLogCapIssueOwnerLoop2752
import SignLogCapIssueFrameAway2752

/-! The endpoints of one owner callback (trace spec, "Physical search and callback
transitions", on bramcohen/w2-installed-grid). The failure frame moves across the
callback by `FrameWord.away`. Use `Ready.total_kept` and split on
the actual status: the status-four return and the stop, last and veto exits are caller
exits (tag 0 or 4 at l.link); resume is the second seek checkpoint; select returns tag
one with `Done`. Building J from resume, and the selected continuation, are left to their
own lemmas. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query Outside)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 8000

variable {entry tree v : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {r : Row} {l : Tree}

/-- One callback from an offer: a caller exit, a resumed seek, or a selected return. -/
theorem callback_exits (ready : OwnerPass.Ready l v) (f : OwnerFrame entry tree h mark fs i j p v)
    (owner : failedStage r = .owner) (link : l.link = r.caller) :
    ∃ y n, Prefix SignerLog.image h ownerStop v y n ∧ n ≤ 12265 ∧
      (CallerExit entry tree h mark fs i j p y ∨
        (Signer.Scan.Stores.OwnerOffer.Callback.Done l v y (h (query v)) ∧
          Signer.Scan.Stores.OwnerOffer.Callback.Resume l v y) ∨
        (Signer.Scan.Stores.OwnerOffer.Callback.Done l v y (h (query v)) ∧
          y.getReg .x10 = 1 ∧ y.pc = l.link)) := by
  obtain ⟨t,n,path,cost,four|done⟩ := ready.total_kept h
  · obtain ⟨_,_,pc,x10,sp,keep⟩ := four
    exact ⟨t,n,path,cost,.inl ⟨r,owner,pc.trans link,
      f.move (fun q hq => keep q hq.away.1) sp,.inl x10⟩⟩
  · have fr : OwnerFrame entry tree h mark fs i j p t :=
      f.move (fun q hq => done.frame q hq.away.1 hq.away.2) done.base
    refine ⟨t,n,path,cost,?_⟩
    cases done.exit with
    | stop _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inr e.2⟩
    | last _ _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inl e.2⟩
    | resume _ _ go => exact .inr (.inl ⟨done,go⟩)
    | veto _ _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inl e.2⟩
    | select _ _ e _ => exact .inr (.inr ⟨done,e.2,e.1⟩)

#print axioms callback_exits
end Alias29.U2752.LogCap
