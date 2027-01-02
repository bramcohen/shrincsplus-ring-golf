import SignLogCapMomentSharedEnds2752
import SignLogCapMomentPaidBankReturn2752
import SignLogCapMomentTapeCharge2752

/-! Transfer the priced native Owner tape to the scheduled first stop.
See docs/reduction/SharedOwnerScheduledHard2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image sub)
open SignerLog.Scan
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch nextReady BankFrom a5_owner_priced_cut)
open Signer.Scan.Attached (revealSteps advanceCost)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (widthBlocks)
open Uniform2754.Calls.Digest (width)
open Uniform2754.Calls.Retry (widthIndex)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem shared_owner_block_cap_of_handoff {D : Finset Query} {α : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (j : Level) (s : Fin 3)
    (g : D → BitVec 256) (paid : Paid) {d w u z : MachineState} {y : ℕ}
    (launch : Launch paid d w) (ready : nextReady paid d w .ht0 y u)
    (handoff : Prefix image paid.h (PathWindow.nextStop .ht0) u z
      (revealSteps .ht0 + advanceCost .ht0))
    (bank : BankFrom paid.tree paid.old)
    (sameHash : paid.h = hashOf ((m,g) : Sample D))
    (sameEntry : paid.entry = entryOf sub sk ((m,g) : Sample D))
    (sameTree : paid.tree = keyedView tree0 top ((m,g) : Sample D))
    (sameMark : Signer.TopTokens.mark paid.roots = keyedView mark0 top ((m,g) : Sample D))
    (sameScan : paid.i = i) (sameLevel : paid.j = j.val) :
    let run := runC sk top m i r0
    let next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j next
    let e := Chain.stageEnd run (e0C sk top m i tree0 mark0 s) stop
    runState sub sk (m,g) (e s.val g) = z →
      runBlocks sub sk (m,g) (e (s.val+1) g) - runBlocks sub sk (m,g) (e s.val g) ≤
        widthBlocks (widthIndex (width paid.p)) + 1250000 := by
  intro run next stop e sameRing
  let a := e s.val g
  let x : Sample D := (m,g)
  by_cases live : openC a (run g a)
  · obtain ⟨t,qs,timed,_,cost,exit⟩ := a5_owner_priced_cut launch ready handoff bank
    rw [sameHash,← sameRing] at timed
    obtain ⟨k,_,atState,requests⟩ := timed_calls_after sk x live.2 timed
    have ends : stop s.val (a+k) (run g (a+k)) := by
      rcases exit with typed|cut
      · apply Or.inr
        apply Or.inl
        change sharedNext sk m i tree0 mark0 j s s.val (ctxOf sk top m i r0 g)
          (runState sub sk x (a+k))
        rw [atState]
        simpa only [sharedNext,if_neg (Nat.lt_irrefl s.val)] using typed
      · apply Or.inr
        apply Or.inr
        change readyC sk m i tree0 mark0 j (ctxOf sk top m i r0 g) (runState sub sk x (a+k))
        rw [atState]
        apply (readyC_iff sk top m i r0 tree0 mark0 j g t).mpr
        right
        simpa only [readyOf,sameEntry,sameTree,sameHash,sameMark,sameScan,sameLevel] using cut
    have charge := first_after_tape_charge_le sk x run (stop s.val) g live.2 requests ends
    change runBlocks sub sk x (Chain.firstAfter run (stop s.val) a g) -
      runBlocks sub sk x a ≤ _
    exact charge.trans (by omega)
  · have immediate : stop s.val a (run g a) := Or.inl live
    have exists_ : ∃ k, a ≤ k ∧ stop s.val k (run g k) := ⟨a,le_rfl,immediate⟩
    have same : e (s.val+1) g = a := by
      change Chain.firstAfter run (stop s.val) a g = a
      unfold Chain.firstAfter
      rw [dif_pos exists_]
      exact le_antisymm (Nat.find_min' exists_ ⟨le_rfl,immediate⟩) (Nat.find_spec exists_).1
    rw [same]
    change runBlocks sub sk x a - runBlocks sub sk x a ≤ _
    simp only [Nat.sub_self,Nat.zero_le]

#print axioms shared_owner_block_cap_of_handoff
end
end Alias29.U2752.LogCap.Price
