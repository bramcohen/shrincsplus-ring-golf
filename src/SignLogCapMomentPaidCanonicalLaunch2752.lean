import SignLogCapMomentPaidCanonicalBoot2752
import SignLogCapMomentPaidInitialTrace2752
import SignLogBootComplete2752

/-! Launch the A5 comparison from the same canonical shared scan.
See docs/reduction/SharedPaidCanonicalLaunch2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image sub)
open Signer.Scan (reply)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.Phys (selectPhys)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch TopBank)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

/-- The physical launch of any selected paid cut with its retained bank. -/
theorem canonical_selected_launch {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} {p : Place} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (sel : selectPhys (markK sk x) (fsAt sub sk (treeK sk) (markK sk) i x) (scanReply sub sk i x) = some p)
    (bank : TopBank (cutState sub sk (treeK sk) (markK sk) i x)) :
    let old := cutState sub sk (treeK sk) (markK sk) i x
    ∃ (paid : Paid) (d w : MachineState), paid.sk = sk ∧ paid.m = x.1 ∧ paid.h = hashOf x ∧
      paid.tree = treeK sk x ∧ Signer.TopTokens.mark paid.roots = markK sk x ∧
      paid.fs = fsAt sub sk (treeK sk) (markK sk) i x ∧ paid.i = i ∧ paid.j = j.val ∧ paid.old = old ∧
      Launch paid d w ∧ TimedCalls (hashOf x) image (reply old (scanReply sub sk i x)) w [] ∧
      TimedCalls (hashOf x) image old w [scanQuery sub sk i x] := by
  intro old
  obtain ⟨roots,root,mark,returned,front,started⟩ := canonical_paid_startup sk x live
  have physical := fsAt_scanAt sub sk (treeK sk) (markK sk) live
  obtain ⟨t,pay,tail,trace⟩ := selected_paid_scan_trace physical sel
  rw [mark] at physical sel
  let paid : Paid :=
    ⟨sk,x.1,hashOf x,roots,treeK sk x,fsAt sub sk (treeK sk) (markK sk) i x,i,j.val,
      old,t,p,root,returned,front,started,physical,sel,pay⟩
  obtain ⟨d,w,_,_,steps,_,_,launch⟩ := BootProof.physicalLaunchGoal paid bank
  have rest : TimedCalls (hashOf x) image t w [] := TimedCalls.of_steps steps
  exact ⟨paid,d,w,rfl,rfl,rfl,rfl,mark.symm,rfl,rfl,rfl,rfl,launch,tail.trans rest,trace.trans rest⟩

/-- The exact physical launch of a live shared cut with its retained bank. -/
theorem canonical_shared_launch {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j)
    (shared : kindAt sub sk (treeK sk) (markK sk) i x = .shared)
    (bank : TopBank (cutState sub sk (treeK sk) (markK sk) i x)) :
    let old := cutState sub sk (treeK sk) (markK sk) i x
    ∃ (paid : Paid) (d w : MachineState), paid.sk = sk ∧ paid.m = x.1 ∧ paid.h = hashOf x ∧
      paid.tree = treeK sk x ∧ Signer.TopTokens.mark paid.roots = markK sk x ∧
      paid.fs = fsAt sub sk (treeK sk) (markK sk) i x ∧ paid.i = i ∧ paid.j = j.val ∧ paid.old = old ∧
      Launch paid d w ∧ TimedCalls (hashOf x) image (reply old (scanReply sub sk i x)) w [] ∧
      TimedCalls (hashOf x) image old w [scanQuery sub sk i x] := by
  obtain ⟨p,sel⟩ := shared_initial_select sk (treeK sk) (markK sk) shared
  exact canonical_selected_launch sk x live sel bank

#print axioms canonical_selected_launch
#print axioms canonical_shared_launch

end Alias29.U2752.LogCap.Price
