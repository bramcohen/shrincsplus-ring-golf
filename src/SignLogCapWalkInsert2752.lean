import SignLogCapPairCut2752
import SignLogCapWalkPair2752

/-! Charge the root-child prefix of SignLogCapPairCut2752 at its
actual append call, before any directory write. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open LogCap.OwnerWalk (Leg)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open LogHeads (Agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

open TopHash Uniform2752.JoinLabel

theorem paidInsert (h : Hash) (pc : s.pc = loc l.seek 90)
    (pair : PairReady s) (table : HT3.Matched.Table s n m) :
    ∃ w, Leg h s w 1 59 ∧
      w.pc = insertAddr l ∧
      w.getReg .x16 = residue (modulus s) ((h (request s)).extractLsb' 0 64) (mid (h (request s))) ∧
      HT3.Matched.Fresh s (oldNext l w) (h (request s)) n m ∧
      OwnerMatched.Receipt s (oldNext l w) (h (request s)) := by
  let a := h (request s)
  let base := codeBase l
  let z := writeHash (pairState s base) a
  let y := TopHash.pairResult s base a
  let w := TopHash.headed y base
  have p := paidCall h pc pair
  obtain ⟨run,next,data⟩ := pair.reply_shared (site l).pair (pc.trans at_entry.symm) a
  obtain ⟨space,yslot,ymod⟩ := table.space.move data.toFrame
  have pos : z.pc = loc l.seek (90+14) := by
    change codeBase l + 188 + 4 = _
    rw [← OwnerMatched.shift 14,← at_entry,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have test : OwnerWalk.test (headBlocks l) 11 z.pc := by
    rw [pos]; cases l <;> decide +kernel
  obtain ⟨r1,_⟩ := OwnerWalk.transfer (head_old l) (head_new l) test run le_rfl
  obtain ⟨v0,old,tpc,fr,rc⟩ := OwnerMatched.reply (site l) pc pair table a
  have e : v0 = TopHash.stored y base :=
    Steps.det old (run.trans (space.steps_shared (site l).pair next))
  subst e
  have se : TopHash.stored y base = oldNext l w :=
    (stored_eq (l := l) space next).symm
  rw [se] at fr rc
  have r2 := space.head (storeHeadNew l) next
  have run := (p.trans (Leg.steps h r1)).trans (Leg.steps h r2)
  refine ⟨w,run,(headed_pc _ _).trans (append_at l),?_,fr,rc⟩
  exact (headed_x16 data base).trans (by rw [ymod])

#print axioms paidInsert
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
