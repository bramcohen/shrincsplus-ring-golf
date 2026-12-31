import SignLogCapChildChoiceHeads2752
import SignLogCapChildBeforePaid2752

/-! See docs/reduction/SignLogCapChildChoices2752.md. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan Scan.Stores
set_option autoImplicit false
variable {entry t : MachineState}

theorem Choices.above (c : Choices entry) (fr : Scan.Stores.Owner.LogRows.ChoiceKeep.Above entry t) : Choices t := by
  intro j d
  have span : 0x800000 ≤ (OwnerFinish.bank j d).toNat ∧
      (OwnerFinish.bank j d).toNat + 16 < 2^64 := by
    rw [OwnerFinish.bank,Reveal.atN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have same : Reveal.lowerValue t (OwnerFinish.bank j d) =
      Reveal.lowerValue entry (OwnerFinish.bank j d) := by
    unfold Reveal.lowerValue
    rw [fr _ span.1,fr _ ?_,fr _ ?_]
    all_goals
      have h8 : (8 : Word).toNat = 8 := rfl
      have h16 : (16 : Word).toNat = 16 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)]
      omega
  rw [same]
  exact c j d

end Alias29.U2752.Signer.OwnerMenu

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)
open Alias29.Images.FieldTree renaming Node → TopNode
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (startup launch owner_startup)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : TopNode × TopNode}

variable {tree : MachineState}

theorem OwnerBoot.choices (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (choices : Signer.OwnerMenu.Choices (evalWithAnswerFn h (LogCap.bothRun sk m)).1) :
    Signer.OwnerMenu.Choices (evalWithAnswerFn h (launch sk m)) := by
  obtain ⟨frame,budget,safe,span⟩ := before
  have start := (frame.front budget safe span top).2
  have limit := budget.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  rw [start.launch_eq.1,LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid]
  exact choices.above fun x hx => LogCap.first_mem _ _ (.inr (by omega))

open Alias29.U2752.SignerLog.Scan.TargetStages (install_above decode_above)

theorem ownerChoices (init : Signer.OwnerMenu.Choices boot)
    (sa : Salt) (a : BitVec 256) (p : Place) (target : Nat) :
    Signer.OwnerMenu.Choices ((ownerStart boot sa a p target).setPC 0x69cc) := by
  apply init.above
  intro x hx
  change (ownerStart boot sa a p target).getMem x = boot.getMem x
  unfold ownerStart
  exact (install_above _ _ _ _ x (by omega)).trans (decode_above _ _ _ _ x (by omega))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
