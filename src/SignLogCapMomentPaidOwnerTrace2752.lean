import SignLogA5PairedBody2752
import SignLogCapMomentPaidHTBodyTrace2752
import SignLogCapMomentSetup2752
import Uniform2752SignSheet15
import Uniform2754CallsWidth
import Uniform2754CallsRetry

/-! The permitted physical Owner trace through the paired budget.
See docs/reduction/SharedPaidOwnerPhysicalTrace2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (HasCounts permitted_off_message)
open Alias29.U2752.LogCap.Price (TimedCalls listBlocks listBlocks_append)
open Alias29.U2752.Retained (Kept)
open Alias29.U2752.Signer.Scan.Attached.Route (Ring height)
open Alias29.U2752.Signer.Scan (retryExtra RingRows)
open Alias29.U2752.LogCap.OwnerPass (slots)
open Uniform2754.Calls.Digest (width tier)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.SignSheet15 (widthBlocks)
open Issue (Prefix ownerStop)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

/-- The fixed block price is carried by the same tape that reaches the first seek. -/
theorem Front.owner_fixed_timed {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b) :
    ∃ qs : List Query, TimedCalls x.h image s a qs ∧
      (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (qs.map Query.blocks).sum = Alias29.U2752.Signer.Scan.RingRows.price (height x.p).value.toNat 44 := by
  obtain ⟨i,receipt,_⟩ := front.fixedTape
  obtain ⟨path,qs,trace,allowed,blocks⟩ := receipt
  exact ⟨qs,TimedCalls.of_stopped path trace,allowed,blocks⟩

theorem width_at_owner_height (p : Uniform2752.Digest.Place) :
    width p = (match height p with | .four => .w16 | .five => .w32 | .six => .w64) := by
  unfold width tier Alias29.rawMass Alias29.multiplicity height
  by_cases a : p.2.1.val < 960 <;> by_cases b : p.2.2.2.val < 312 <;> simp [a,b]

private theorem owner_block_limit (p : Uniform2752.Digest.Place) :
    RingRows.price (height p).value.toNat 44 +
      (match height p with | .four => 54916 | .five => 56420 | .six => 63620) +
      560*(height p).count + 1150000 + 97 ≤ widthBlocks (widthIndex (width p)) + 1250000 := by
  obtain ⟨a,b,c⟩ := RingRows.prices
  obtain ⟨x,y,z,_⟩ := Uniform2754.Calls.exactCosts
  rw [width_at_owner_height]
  generalize height p = h
  cases h
  · change RingRows.price 4 44 + 54916 + 8960 + 1150000 + 97 ≤ 2061372
    rw [a,x]
    decide
  · change RingRows.price 5 44 + 56420 + 17920 + 1150000 + 97 ≤ 2078683
    rw [b,y]
    decide
  · change RingRows.price 6 44 + 63620 + 35840 + 1150000 + 97 ≤ 2102862
    rw [c,z]
    decide

/-- The installed ring-to-return tape fits the hard owner cap at its actual width. -/
theorem Front.owner_priced_stop {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b) (rows : OrdinaryRows x a)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) :
    ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
      (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      listBlocks qs + 97 ≤ widthBlocks (widthIndex (width x.p)) + 1250000 ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨fixed,fixedTimed,fixedAllowed,fixedBlocks⟩ := front.owner_fixed_timed
  obtain ⟨v,k,blocks,tape,searchCost,ending⟩ := Live.pairedSeeksBlocks front rows launch init
  obtain ⟨path,search,requests,permittedSearch,sum⟩ := tape
  have timed := fixedTimed.trans (TimedCalls.of_stopped path requests)
  have allowed : ∀ q ∈ fixed ++ search, permitted (.leaf x.p) q := by
    intro q mem
    exact (List.mem_append.mp mem).elim (fixedAllowed q) (permittedSearch q)
  have amount : slots a = 1150000 := by unfold slots; rw [front.fresh.1.1] <;> rfl
  have cost : listBlocks (fixed ++ search) + 97 ≤
      widthBlocks (widthIndex (width x.p)) + 1250000 := by
    change listBlocks fixed = RingRows.price (height x.p).value.toNat 44 at fixedBlocks
    change listBlocks search = blocks at sum
    rw [listBlocks_append,fixedBlocks,sum]
    rw [Live.blockAllowance,Live.Reserve.slotCredit_initial_values front.pair.first,
      Cache.blockCredit_empty,amount] at searchCost
    have limit := owner_block_limit x.p
    omega
  rcases ending with typed | ⟨j,retry,stack,frame,counts,kept⟩
  · exact ⟨v,fixed ++ search,timed,allowed,cost,.inl typed.1⟩
  · obtain ⟨t,last,dry,pc,base,after,lastCount,lastKept⟩ := ownerCutKept x.h v j retry
    have whole : TimedCalls x.h image s t (fixed ++ search) := by
      simpa only [List.append_nil] using timed.trans (TimedCalls.of_stopped last dry)
    exact ⟨t,fixed ++ search,whole,allowed,cost,.inr
      ⟨pc,base.trans stack,(front.lower.trans frame).trans after,
        countTrans s v t (countTrans s a v front.counts counts) lastCount,
        (front.kept.trans kept).trans lastKept⟩⟩

theorem launch_owner_priced_stop {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    ∃ (s t : MachineState) (qs : List Query), Prefix image x.h ownerStop u s 359 ∧
      Ring retryExtra x.old d x.p x.n x.k s ∧ HasCounts s ∧ BankFrom x.old s ∧
      TimedCalls x.h image s t qs ∧ (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      listBlocks qs + 97 ≤ widthBlocks (widthIndex (width x.p)) + 1250000 ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨s,a,b,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,qs,timed,allowed,cost,out⟩ := front.owner_priced_stop rows launch init
  exact ⟨s,t,qs,front.pre,front.ring,front.table,front.topBank,timed,allowed,cost,out⟩

#print axioms launch_owner_priced_stop

/-- Preserve the physical query list and its exact endpoint through both outcomes. -/
theorem Front.owner_timed_stop {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b)
    (tail : pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
      (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨v,_,_,_,⟨actual,qs,requests,allowed⟩,_,result⟩ := front.prependBudget tail
  have trace := TimedCalls.of_stopped actual requests
  rcases result with ⟨typed,_,_,_⟩ | ⟨k,_,retry,_,stack,frame,count,kept,_,_⟩
  · exact ⟨v,qs,trace,allowed,.inl typed⟩
  · obtain ⟨t,path,dry,pc,base,after,lastCount,lastKept⟩ := ownerCutKept x.h v k retry
    have timed : TimedCalls x.h image s t qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_stopped path dry)
    exact ⟨t,qs,timed,allowed,.inr ⟨pc,base.trans stack,frame.trans after,
      countTrans s v t count lastCount,kept.trans lastKept⟩⟩

/-- Keep the frame from the actual scan to the physical Owner ring. -/
theorem launch_owner_timed_stop_kept {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    ∃ (s t : MachineState) (qs : List Query), Prefix image x.h ownerStop u s 359 ∧
      Ring retryExtra x.old d x.p x.n x.k s ∧ HasCounts s ∧ BankFrom x.old s ∧
      TimedCalls x.h image s t qs ∧ (∀ q ∈ qs, permitted (.leaf x.p) q) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨s,a,b,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,qs,timed,allowed,out⟩ := front.owner_timed_stop (Live.pairedSeeks front rows launch init)
  exact ⟨s,t,qs,front.pre,front.ring,front.table,front.topBank,timed,allowed,out⟩

theorem launch_owner_timed_stop {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    ∃ (s t : MachineState) (qs : List Query), Prefix image x.h ownerStop u s 359 ∧
      Ring retryExtra x.old d x.p x.n x.k s ∧ HasCounts s ∧
      TimedCalls x.h image s t qs ∧ (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      (Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
        LowerFrame s t ∧ countFrame s t ∧ Kept s t)) := by
  obtain ⟨s,t,qs,pre,ring,table,_,trace,allowed,ending⟩ := launch_owner_timed_stop_kept launch ready init
  exact ⟨s,t,qs,pre,ring,table,trace,
    fun q hq => permitted_off_message (allowed q hq) x.entry,ending⟩

#print axioms Front.owner_timed_stop
#print axioms launch_owner_timed_stop_kept
#print axioms launch_owner_timed_stop

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
