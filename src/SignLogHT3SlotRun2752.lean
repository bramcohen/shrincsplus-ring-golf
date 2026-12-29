import SignLogHT3Fill2752
import SignLogHT3Saved2752
import SignLogHT3SlotRoot2752
import SignLogHT3FixedRun2752

/-! See docs/reduction/SignLogHT3SlotRun2752.md. -/
namespace Alias29.U2752.HT3.FixedBatch.Slot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
open TopHash (PairReady)
open PendingRead (Ended)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def drain (turns cap n reserve : Nat) := 26 + 6041*turns + fill cap n + reserve

def Run (im : Image) (s : MachineState) (ra : Word) (limit cap : Nat) :=
  ∀ h : Hash, ∃ t x c, Ended ra cap t x c ∧ Hit ra t ∧ SavedWords s t ∧ c.steps ≤ limit ∧
    FixedSegment im h (Eq t) s c.blocks (c.steps + 17*c.blocks)

variable {im : Image} {b ra : Word} {s t : MachineState} {g : Loop.Layout}
  {bound cap k p m limit : Nat}

theorem Run.pre (saved : SavedWords s t) (st : Steps im s k k t)
    (tail : Run im t ra limit cap) (le : k+limit ≤ bound) : Run im s ra bound cap := by
  intro hash
  obtain ⟨u,x,c,r,hit,words,lim,run⟩ := tail hash
  refine ⟨u,x,(ExecCost.mk k k 0 0).add c,⟨r.pc,r.status,r.nodes,?_,?_,?_⟩,
    hit,saved.trans words,(Nat.add_le_add_left lim _).trans le,?_⟩
  · simpa only [ExecCost.add,Nat.zero_add] using r.blocks
  · simp only [ExecCost.add,Nat.zero_add,r.calls]
  · simp only [ExecCost.add,r.price]; omega
  · simpa only [ExecCost.add,Nat.zero_add,Nat.add_assoc] using FixedSegment.steps st run

theorem weaken {limit' cap' : Nat} (a : Run im s ra limit cap)
    (le : limit ≤ limit') (hi : cap ≤ cap') : Run im s ra limit' cap' := by
  intro hash
  obtain ⟨u,x,c,r,hit,words,lim,run⟩ := a hash
  exact ⟨u,x,c,⟨r.pc,r.status,r.nodes,r.blocks.trans hi,r.calls,r.price⟩,hit,words,lim.trans le,run⟩

theorem small_child (cap : g.cap = 1492) (r : g.r ≤ 1492) (a : g.m ≤ 543) (b : g.n ≤ 543) :
    cost g ≤ 49220909 := by
  have count : Loop.comparisons g ≤ (543+1)*543 :=
    Nat.mul_le_mul (Nat.add_le_add_right b _) a
  have start : Loop.setup g ≤ 11 := by unfold Loop.setup; split <;> decide
  unfold cost allowance
  rw [cap]
  omega

theorem batch_then (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : Loop.Input g p m s) (fr : 0x58208 ≤ g.f) (base : 0x58208 ≤ g.a)
    (rest : ∀ t ys c, Loop.Batch im b g p m s t ys c → Run im t ra bound cap) :
    Run im s ra (cost g + bound) (g.cap + cap) := by
  intro hash
  obtain ⟨u,ys,c,o,a,lim,price,run⟩ := batch code pc input hash
  obtain ⟨v,x,d,r,hit,words,le,tail⟩ := rest _ _ _ a hash
  have cy := a.cycles
  refine ⟨v,x,c.add d,⟨r.pc,r.status,r.nodes,Nat.add_le_add a.blocks r.blocks,?_,?_⟩,
    hit,(SavedWords.batch a fr base).trans words,Nat.add_le_add lim le,?_⟩
  · simp only [ExecCost.add,a.calls,r.calls]
  · simp only [ExecCost.add,a.cycles,r.price]; omega
  · exact (join run tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

theorem request_table {i : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : Matched.Table s i m) (pair : PairReady s)
    (fr : 0x58208 ≤ (s.getReg .x4).toNat) (base : 0x58208 ≤ (TopHash.start s).toNat) (limit cap : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a i m → Run im t ra limit cap) :
    Run im s ra (14+(7*i+37+limit)) (1+cap) := by
  intro hash
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let q := hashInput (TopHash.pairState s (loc b 206))
  obtain ⟨u,j,step,le,ins⟩ := PendingRead.priced_reply code pc pair v (hash q)
  obtain ⟨t,x,c,r,hit,words,lim,run⟩ := next _ _ ins hash
  have one : q.blocks = 1 := by unfold q; rw [call.input]; rfl
  refine ⟨t,x,(ExecCost.mk (14+j) (14+j+147) 1 1).add c,
    ⟨r.pc,r.status,r.nodes,Nat.add_le_add_left r.blocks 1,?_,?_⟩,hit,
    (SavedWords.insert v ins fr base).trans words,?_,?_⟩
  · simp only [ExecCost.add,r.calls]
  · simp only [ExecCost.add,r.price]; omega
  · simp only [ExecCost.add]; omega
  · have path := FixedSegment.steps call.prep
      (FixedSegment.hash call.op call.ports.mode call.valid (.steps step run))
    exact path.weaken (by change q.blocks+c.blocks ≤ 1+c.blocks; rw [one])
      (by simp only [ExecCost.add]; omega)

#print axioms Run.pre
#print axioms request_table
#print axioms small_child
#print axioms batch_then
end Alias29.U2752.HT3.FixedBatch.Slot
