import SignLogHT3BatchPrice2752
import SignLogHT3FixedRoot2752

/-! See docs/reduction/SignLogHT3SlotRoot2752.md. -/
namespace Alias29.U2752.HT3.FixedBatch.Slot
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

def cost (g : Loop.Layout) := Loop.setup g + allowance g (Loop.comparisons g) g.cap

theorem child (cap : g.cap = 7183) (r : g.r ≤ 7183) (a : g.m ≤ 1492) (b : g.n ≤ 1492) :
    cost g ≤ 1101857280 := by
  have count : Loop.comparisons g ≤ (1492+1)*1492 :=
    Nat.mul_le_mul (Nat.add_le_add_right b _) a
  have start : Loop.setup g ≤ 11 := by unfold Loop.setup; split <;> decide
  unfold cost allowance
  rw [cap]
  omega

def Hit (ra : Word) (t : MachineState) : Prop :=
  t.getReg .x10 ≠ 0 → ∃ u m n i j, Root.Accepted u t ra m n i j

theorem terminal {x : Option Pair} (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (v : Last.Ready s b ra m n) (sel : Last.Pick s m n x) :
    ∃ t k, Steps im s k k t ∧ k ≤ Last.rootCost m n ∧
      Root.Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) ∧ Hit ra t := by
  rcases sel with ⟨none,rfl⟩|⟨i,j,hit,rfl⟩
  · obtain ⟨t,run,out⟩ := Root.miss code.batch ret v.toReady none
    exact ⟨t,_,run,by unfold Root.missCost Last.rootCost; omega,out,
      fun ne => (ne out.flag).elim⟩
  · obtain ⟨t,run,out⟩ := Root.accept code.batch ret v.toReady hit (v.aligned i j hit)
    exact ⟨t,_,run,Root.success_le hit,out.toReturned,fun _ => ⟨s,m,n,i,j,out⟩⟩

theorem last (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (v : Loop.Input g 0x92040 m s) (ctx : Last.Context s g ra d n) (hash : Hash) :
    ∃ t x c, Last.Exit im b ra g m n s t x c ∧ Hit ra t ∧ c.steps ≤ cost g + Last.rootCost g.cap n ∧
      FixedSegment im hash (Eq t) s c.blocks (c.steps + 17*c.blocks) := by
  obtain ⟨u,ys,a,o,out,bound,price,path⟩ := batch code pc v hash
  obtain ⟨x,sel⟩ := Last.pick u (survivors ys).length n
  obtain ⟨t,k,run,le,r,hit⟩ := terminal code ret (Last.ready v ctx out) sel
  have count := (TopBatch.survivors_length ys).trans out.size
  have mono := Nat.mul_le_mul_left (8*n+6) count
  have cy := out.cycles
  refine ⟨t,x,a.add ⟨k,k,0,0⟩,⟨r.pc,r.flag,r.limbs,out.blocks,out.calls,?_,
    u,ys,a,k,out,sel,run,r,rfl⟩,hit,?_,?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,cost,Last.rootCost]
    unfold Last.rootCost at le
    omega
  · have tail : FixedSegment im hash (Eq t) u 0 k := .steps run (.next rfl)
    exact (join path tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

theorem front (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (p : Before.Initial s ra) (a : Before.Incoming s z) (closed : Before.Closed s z) :
    Reports im s (cost z.three + Before.dispatch z) (Before.Handoff im b ra z s) := by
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
    ∃ t x c, Before.Exit im b ra z s t x c ∧ Hit ra t ∧ c.steps ≤ 2616521610 ∧
      FixedSegment im hash (Eq t) s c.blocks (c.steps + 17*c.blocks) := by
  obtain ⟨u,ys,c,o,out,bound,price,path⟩ := front code pc p a closed hash
  obtain ⟨v,ctx⟩ := out.inputs
  obtain ⟨t,x,e,r,hit,lim,tail⟩ := last code ret out.pc v ctx hash
  have lo := out.blocks
  have hi : e.blocks ≤ 7183 := r.blocks
  have cy := out.price
  refine ⟨t,x,c.add e,⟨r.pc,r.status,r.nodes,?_,?_,?_,u,ys,c,e,out,r,rfl⟩,
    hit,?_,?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,out.calls,r.calls]
  · simp only [ExecCost.add,out.price,r.price]; omega
  · have left := child (g := z.two) rfl z.left z.four z.five
    have right := child (g := z.three) rfl z.right z.six z.seven
    have seek : Before.dispatch z ≤ 25 := by unfold Before.dispatch; split <;> decide
    have hroot : Last.rootCost z.two.cap (survivors ys).length ≤ 412807025 := by
      have := out.size
      change (8*(survivors ys).length+6)*7183+15 ≤ _
      omega
    simp only [ExecCost.add]; omega
  · exact (join path tail).weaken le_rfl (by simp only [ExecCost.add]; omega)

theorem segment (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (p : Before.Initial s ra) (a : Before.Incoming s z) (closed : Before.Closed s z)
    (hash : Hash) :
    FixedSegment im hash (fun t => Hit ra t ∧ ∃ x c, Before.Exit im b ra z s t x c)
      s 14366 2616765832 := by
  obtain ⟨t,x,c,out,hit,le,path⟩ := before code ret pc p a closed hash
  have hi := out.blocks
  refine FixedSegment.weaken (path.bind (b' := 0) (o' := 0) ?_) hi (by omega)
  rintro _ rfl
  exact .next ⟨hit,x,c,out⟩

#print axioms child
#print axioms terminal
#print axioms last
#print axioms before
#print axioms segment
end Alias29.U2752.HT3.FixedBatch.Slot
