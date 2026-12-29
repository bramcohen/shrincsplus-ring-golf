import SignLogHT3FixedBatch2752
import HT3BeforePair2752

/-! See docs/reduction/SignLogHT3FixedRoot2752.md. -/
namespace Alias29.U2752.HT3.FixedBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items survivors)
open TopCombine (loc)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {im : Image} {s t u : MachineState} {b ra : Word} {h : Hash}
    {i j k l m n d : Nat} {g : Loop.Layout} {z : Before.Counts}

theorem join (a : FixedSegment im h (Eq t) s i j) (e : FixedSegment im h (Eq u) t k l) :
    FixedSegment im h (Eq u) s (i+k) (j+l) :=
  a.bind fun _ eq => eq ▸ e

theorem last (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (v : Loop.Input g 0x92040 m s) (ctx : Last.Context s g ra d n) (hash : Hash) :
    ∃ t x c, Last.Exit im b ra g m n s t x c ∧ c.steps ≤ Last.limit g n ∧
      FixedSegment im hash (Eq t) s c.blocks (c.steps + 17*c.blocks) := by
  obtain ⟨u,ys,a,o,out,bound,price,path⟩ := batch code pc v hash
  obtain ⟨x,sel⟩ := Last.pick u (survivors ys).length n
  obtain ⟨t,k,run,le,r⟩ := Last.terminal code ret (Last.ready v ctx out) sel
  have count := (TopBatch.survivors_length ys).trans out.size
  have mono := Nat.mul_le_mul_left (8*n+6) count
  have cy := out.cycles
  refine ⟨t,x,a.add ⟨k,k,0,0⟩,⟨r.pc,r.flag,r.limbs,out.blocks,out.calls,?_,
    u,ys,a,k,out,sel,run,r,rfl⟩,?_,?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Last.limit,Last.rootCost]
    unfold Last.rootCost at le
    omega
  · have tail : FixedSegment im hash (Eq t) u 0 k := .steps run (.next rfl)
    exact (join path tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

theorem front (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (p : Before.Initial s ra) (a : Before.Incoming s z) (closed : Before.Closed s z) :
    Reports im s (Before.front z) (Before.Handoff im b ra z s) := by
  intro hash
  obtain ⟨u,ys,c,o,out,bound,price,path⟩ := batch code pc (p.right a) hash
  obtain ⟨here,two,mem⟩ := Before.transfer p a out
  obtain ⟨t,steps,atTwo,live,keep⟩ := Before.seek two code here (mem.closed closed)
  have tail : FixedSegment im hash (Eq t) u 0 (Before.dispatch z) := .steps steps (.next rfl)
  refine ⟨t,ys,c.add ⟨Before.dispatch z,Before.dispatch z,0,0⟩,o+Before.dispatch z,
    ⟨live,atTwo,out.blocks,out.calls,?_,u,c,out,steps,keep,rfl⟩,
    Nat.add_le_add_right bound _,?_,join path tail⟩
  · simp only [ExecCost.add,Nat.add_zero,out.cycles]; omega
  · simp only [ExecCost.add]; omega

theorem before (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (p : Before.Initial s ra) (a : Before.Incoming s z) (closed : Before.Closed s z)
    (hash : Hash) :
    ∃ t x c, Before.Exit im b ra z s t x c ∧ c.steps ≤ Before.limit z ∧
      FixedSegment im hash (Eq t) s c.blocks (c.steps + 17*c.blocks) := by
  obtain ⟨u,ys,c,o,out,bound,price,path⟩ := front code pc p a closed hash
  obtain ⟨v,ctx⟩ := out.inputs
  obtain ⟨t,x,e,r,lim,tail⟩ := last code ret out.pc v ctx hash
  have lo := out.blocks
  have hi : e.blocks ≤ 7183 := r.blocks
  have cy := out.price
  refine ⟨t,x,c.add e,⟨r.pc,r.status,r.nodes,?_,?_,?_,u,ys,c,e,out,r,rfl⟩,
    Nat.add_le_add bound (lim.trans (Before.max_left z out.size)),?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,out.calls,r.calls]
  · simp only [ExecCost.add,out.price,r.price]; omega
  · exact (join path tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

#print axioms last
#print axioms front
#print axioms before
end Alias29.U2752.HT3.FixedBatch
