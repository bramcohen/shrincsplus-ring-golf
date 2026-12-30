import SignLogCapPairRun2752
import SignLogHeapRuleMatchRun2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open LogHeads (Agree)
open Matched (restore restore_agree)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

/-- The nonroot match on the installed image with the sharper exit. -/
theorem nonroot_stored (h : Hash) (pc : s.pc = loc l.seek 90)
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ t k tw, Prefix image h ownerStop s t k ∧ TracePrefix h ownerStop s t k [request s] ∧
      k ≤ 7*n+55 ∧ LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted l.seek 90 s r (h (request s)) n m ∧ Agree r t := by
  obtain ⟨p,q⟩ := pair_call' h pc pair
  obtain ⟨v,u,_,quiet,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨x,y⟩ := quiet.sound h
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_new h upc (layout_agree A f.layout)
  obtain ⟨tw,st,spec,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  refine ⟨t,_,tw,(p.trans x).trans last,(q.trans y).trans trace,?_,
    stored_agree st (restore_agree v t),spec,_,ins,restore_agree v t⟩
  have := charge_le' (u.getReg .x7)
  omega

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
