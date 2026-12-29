import SignLogHT3RecordExit2752
import SignLogHT3SlotRun2752

/-! See docs/reduction/SignLogHT3RecordRun2752.md. Adapted from SignLogHT3SlotRun2752. -/
namespace Alias29.U2752.HT3.FixedBatch.Checked
open Slot
open SignerLog.HT3Walk.Bank (Sound Band)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
open TopHash (PairReady)
open PendingRead (Ended)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {entry : MachineState}

def Run (entry : MachineState) (im : Image) (s : MachineState) (ra : Word) (limit cap : Nat) :=
  ∀ h : Hash, ∃ t x c, Ended ra cap t x c ∧ Certified entry ra t ∧ c.steps ≤ limit ∧
    FixedSegment im h (Eq t) s c.blocks (c.steps + 17*c.blocks)

variable {im : Image} {b ra : Word} {s t : MachineState} {g : Loop.Layout}
  {bound cap k p m limit : Nat}

theorem Run.pre (st : Steps im s k k t)
    (tail : Run entry im t ra limit cap) (le : k+limit ≤ bound) : Run entry im s ra bound cap := by
  intro hash
  obtain ⟨u,x,c,r,hit,lim,run⟩ := tail hash
  refine ⟨u,x,(ExecCost.mk k k 0 0).add c,⟨r.pc,r.status,r.nodes,?_,?_,?_⟩,
    hit,(Nat.add_le_add_left lim _).trans le,?_⟩
  · simpa only [ExecCost.add,Nat.zero_add] using r.blocks
  · simp only [ExecCost.add,Nat.zero_add,r.calls]
  · simp only [ExecCost.add,r.price]; omega
  · simpa only [ExecCost.add,Nat.zero_add,Nat.add_assoc] using FixedSegment.steps st run

theorem weaken {limit' cap' : Nat} (a : Run entry im s ra limit cap)
    (le : limit ≤ limit') (hi : cap ≤ cap') : Run entry im s ra limit' cap' := by
  intro hash
  obtain ⟨u,x,c,r,hit,lim,run⟩ := a hash
  exact ⟨u,x,c,⟨r.pc,r.status,r.nodes,r.blocks.trans hi,r.calls,r.price⟩,hit,lim.trans le,run⟩

theorem batch_then {j : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : Loop.Input g p m s) (bank : Sound entry s j) (band : Band j g)
    (rest : ∀ t ys c, Loop.Batch im b g p m s t ys c → Sound entry t (j-1) → Run entry im t ra bound cap) :
    Run entry im s ra (cost g + bound) (g.cap + cap) := by
  intro hash
  obtain ⟨u,ys,c,o,a,lim,price,run⟩ := batch code pc input hash
  obtain ⟨v,x,d,r,hit,le,tail⟩ := rest _ _ _ a (bank.batch band code pc input a) hash
  have cy := a.cycles
  refine ⟨v,x,c.add d,⟨r.pc,r.status,r.nodes,Nat.add_le_add a.blocks r.blocks,?_,?_⟩,
    hit,Nat.add_le_add lim le,?_⟩
  · simp only [ExecCost.add,a.calls,r.calls]
  · simp only [ExecCost.add,a.cycles,r.price]; omega
  · exact (join run tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

theorem request_table {i : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : Matched.Table s i m) (pair : PairReady s)
    (limit cap : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a i m → Run entry im t ra limit cap) :
    Run entry im s ra (14+(7*i+37+limit)) (1+cap) := by
  intro hash
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let q := hashInput (TopHash.pairState s (loc b 206))
  obtain ⟨u,j,step,le,ins⟩ := PendingRead.priced_reply code pc pair v (hash q)
  obtain ⟨t,x,c,r,hit,lim,run⟩ := next _ _ ins hash
  have one : q.blocks = 1 := by unfold q; rw [call.input]; rfl
  refine ⟨t,x,(ExecCost.mk (14+j) (14+j+147) 1 1).add c,
    ⟨r.pc,r.status,r.nodes,Nat.add_le_add_left r.blocks 1,?_,?_⟩,hit,
    ?_,?_⟩
  · simp only [ExecCost.add,r.calls]
  · simp only [ExecCost.add,r.price]; omega
  · simp only [ExecCost.add]; omega
  · have path := FixedSegment.steps call.prep
      (FixedSegment.hash call.op call.ports.mode call.valid (.steps step run))
    exact path.weaken (by change q.blocks+c.blocks ≤ 1+c.blocks; rw [one])
      (by simp only [ExecCost.add]; omega)

#print axioms Run.pre
#print axioms request_table
#print axioms batch_then
end Alias29.U2752.HT3.FixedBatch.Checked
