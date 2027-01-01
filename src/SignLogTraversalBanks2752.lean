import SignLogInsertBanks2752
import SignLogHeapBankFrame2752
import HT3RootSigner2752

/-! Induct over the memory effects of the HT3 traversal. Both passes
may perform lazy inserts. Dispatch, partner scans, the switch to batch,
root comparison and the return use the unchanged-memory case.
This is a frame theorem. The execution supplier still supplies the path,
including the live count and room facts at each lazy insertion.

Open goals after the indexed traversal lands
* Build BankFrame from the lower LogHeap phase induction.
* Use that frame in CallBanks.move and CallBanks.selected at the A5
  consumer. Carry the failed endpoint through ScanB.issue_fuel. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {r s t u v : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {i j : Nat}

inductive WalkWrites (r : MachineState) : MachineState → Prop
  | start : WalkWrites r r
  | read {s t : MachineState} : WalkWrites r s → t.mem = s.mem → WalkWrites r t
  | write {s t : MachineState} {j : Nat} {w : Word} : WalkWrites r s → s.getReg .x4 = frame j → j < 824 →
      TopSeek.Write s t w → WalkWrites r t
  | put {s t u v : MachineState} {j n : Nat} {b : Word} : WalkWrites r s → s.getReg .x4 = frame j →
      2 ≤ j → j < 824 → n < cap j → listEnd s j = listStart s j + 32*n →
      Store s t u v n b → WalkWrites r v
  | tip {s t : MachineState} {j a n d : Nat} {b : Word} : WalkWrites r s → 2 ≤ j → j < 824 →
      TopBatch.Tip s (node j) a n d → TopBatch.FinishedTip b s t (node j) a n d →
      WalkWrites r t
  | batch {s t : MachineState} {j : Nat} {im : Image} {b : Word} {p m : Nat} {xs : _} {cost : _} {g : HT3.Loop.Layout} : WalkWrites r s →
      2 ≤ j → j < 824 → g.f = node j → HT3.Loop.Input g p m s →
      HT3.Loop.Batch im b g p m s t xs cost → WalkWrites r t
  | short {s t : MachineState} {j : Nat} {im : Image} {b : Word} {k cycles a n d : Nat} {xs : _} : WalkWrites r s → 2 ≤ j → j < 824 →
      TopBatch.Internal s (node j) a n d → Steps im s k cycles t →
      TopBatch.Returned b s t (node j) a n d xs → WalkWrites r t

theorem WalkWrites.preserve (path : WalkWrites r s) (init : Pool r) :
    Pool s ∧ BankFrame r s := by
  induction path with
  | start => exact ⟨init,fun _ _ _ => rfl⟩
  | read _ eq ih =>
    refine ⟨ih.1.preserve (j := 2) (by decide) ?_,ih.2.trans ?_⟩
    · exact fun z _ _ _ _ _ _ => TopBatch.read_congr eq z
    · intro q _ _
      simp only [MachineState.getMem,eq]
  | write _ ptr hi save ih =>
    have step := ih.1.write ptr hi save
    exact ⟨step.1,ih.2.trans step.2⟩
  | put _ ptr lo hi room count e ih =>
    have step := ih.1.store ptr lo hi room count e
    exact ⟨step.1,ih.2.trans step.2⟩
  | tip _ lo hi input done ih =>
    have step := ih.1.tip lo hi input done
    exact ⟨step.1,ih.2.trans step.2⟩
  | batch _ lo hi site input done ih =>
    have step := ih.1.batch lo hi site input done
    exact ⟨step.1,ih.2.trans step.2⟩
  | short _ lo hi input run done ih =>
    have step := ih.1.short lo hi input run done
    exact ⟨step.1,ih.2.trans step.2⟩

theorem WalkWrites.afterHeap (path : WalkWrites s t)
    (a : HT3.Launch.Loaded .sign h seed ra sp r) (heap : Heap r s c st cur) :
    BankFrame r t :=
  (heap.bankFrame a).trans (path.preserve (heap.pool a)).2

theorem WalkWrites.fromSeek (path : WalkWrites r t) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r t := path.afterHeap a (HT3.Launch.Layout.walkHeap a)

theorem WalkWrites.copied (path : WalkWrites r t) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (boot : StartupBanks r) (done : HT3.Root.Copied t u i j) : StartupBanks u :=
  boot.move ((path.fromSeek a).trans fun q lo _ => done.prior q (by omega))

theorem WalkWrites.saved {m n : Nat} {src : Nat → Word} (path : WalkWrites r t)
    (a : HT3.Launch.Loaded .sign h seed ra sp r) (boot : StartupBanks r)
    (hit : HT3.Root.Accepted t u 0x1010 m n i j)
    (done : Signer.SaveTop.Done (u.setPC 0x1018) v src) : StartupBanks v := by
  apply boot.move
  refine (path.fromSeek a).trans ?_
  intro q lo _
  refine (done.frame q (.inr (by omega))).trans ?_
  change u.getMem q = t.getMem q
  simp only [MachineState.getMem,hit.mem]

#print axioms WalkWrites.preserve
#print axioms WalkWrites.afterHeap
#print axioms WalkWrites.fromSeek
#print axioms WalkWrites.copied
#print axioms WalkWrites.saved
end Alias29.U2752.SignerLog.HT3Walk
