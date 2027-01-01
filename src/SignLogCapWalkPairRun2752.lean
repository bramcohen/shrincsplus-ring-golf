import SignLogCapWalkPair2752
import SignLogCapWalkPairScan2752
import SignLogCapPairSharp2752

/-! Use the reply and store of SignLogCapPairSharp2752 with both cycle
counts exposed, including a possible earlier twin. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open TopHash (PairReady)
open OwnerMatched (request)
open LogHeads (Agree)
open Matched (restore restore_agree)
open LogCap.OwnerWalk (Leg)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {l : Tree} {s : MachineState} {n m : Nat}

theorem paidDeep (h : Hash) (pc : s.pc = loc l.seek 90)
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ t tw, Leg h s t 1 (7*n+72) ∧ LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted l.seek 90 s r (h (request s)) n m ∧ Agree r t := by
  have first := paidCall h pc pair
  obtain ⟨v,u,reply,_,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨t,k,last,bound,done⟩ := paidScan upc (layout_agree A f.layout)
  obtain ⟨tw,st,spec,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  have run := (first.trans (Leg.steps h reply)).trans (Leg.steps h last)
  exact ⟨t,tw,run.weaken le_rfl (by omega),stored_agree st (restore_agree v t),
    spec,_,ins,restore_agree v t⟩

#print axioms paidDeep
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
