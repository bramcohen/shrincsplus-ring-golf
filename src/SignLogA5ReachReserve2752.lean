import SignLogA5ReachBill2752
import SignLogA5ReachBudget2752

/-! Callback reserve on physical states. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.Scan.TargetStages.RowWindow (Charge)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def cycleCredit (s : MachineState) : ℕ := credit s + 30 * slots s

variable {entry tree v : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {r : Row} {l : Tree}

theorem cycleBound (size : slots v ≤ 1150000) : cycleCredit v ≤ 193369778 := by
  have := creditBound size
  unfold cycleCredit
  omega

theorem Ready.cycleEnd (ready : Ready l v) (small : pad v < 14) : 12295 ≤ cycleCredit v := by
  have := ready.reserve small
  have := ready.positive
  unfold cycleCredit
  omega

theorem Ready.cycleStep (ready : Ready l v) (small : pad v < 14)
    (f : OwnerFrame entry tree h mark fs i j p v) (owner : failedStage r = .owner)
    (link : l.link = r.caller) :
    ∃ y o, Charge h v y 1 o ∧ o ≤ cycleCredit v ∧ OwnerFrame entry tree h mark fs i j p y ∧
      (CallerExit entry tree h mark fs i j p y ∨
        (Done l v y (h (query v)) ∧ Resume l v y ∧ o + cycleCredit y ≤ cycleCredit v ∧
          slots y + 1 = slots v ∧ pad y < 14) ∨
        (Done l v y (h (query v)) ∧ y.getReg .x10 = 1 ∧ y.pc = l.link)) := by
  obtain ⟨y,o,run,lim,refused|⟨done,cheap⟩⟩ := ready.billed h
  · obtain ⟨pc,zero,sp,keep⟩ := refused
    have fr := f.move (w := y) (fun q hq => keep q hq.away.1) sp
    exact ⟨y,o,run,lim.trans (ready.cycleEnd small),fr,.inl ⟨r,owner,pc.trans link,fr,.inl zero⟩⟩
  have fr := f.move (w := y) (fun q hq => done.frame q hq.away.1 hq.away.2) done.base
  refine ⟨y,o,run,lim.trans (ready.cycleEnd small),fr,?_⟩
  cases done.exit with
  | stop _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inr e.2⟩
  | last _ _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inl e.2⟩
  | veto _ _ e => exact .inl ⟨r,owner,e.1.trans link,fr,.inl e.2⟩
  | select _ _ e _ => exact .inr (.inr ⟨done,e.2,e.1⟩)
  | resume zero _ go =>
    obtain ⟨cost,dec,next⟩ := creditResume (j := o-30) ready done zero small
      (by omega) (fun no => by have := cheap no; omega)
    refine .inr (.inl ⟨done,go,?_,dec,next⟩)
    unfold cycleCredit
    omega

#print axioms cycleBound
#print axioms Ready.cycleEnd
#print axioms Ready.cycleStep
end Alias29.U2752.LogCap.OwnerPass
