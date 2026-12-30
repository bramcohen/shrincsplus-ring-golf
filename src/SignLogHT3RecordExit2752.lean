import SignLogHT3RecordRoot2752
import SignLogHT3RecordWhole2752
import SignLogHT3SlotRoot2752

/-! See docs/reduction/SignLogHT3RecordExit2752.md. Adapted from SignLogHT3SlotRoot2752. -/
namespace Alias29.U2752.HT3.FixedBatch.Checked
open Slot
open SignerLog.HT3Walk.Bank (Sound Band)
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

variable {entry : MachineState}

def Certified (entry : MachineState) (ra : Word) (t : MachineState) : Prop :=
  t.getReg .x10 ≠ 0 → ∃ u m n i j, Root.Accepted u t ra m n i j ∧
    Root.Readable u i j ∧ Launch.CallerFrame entry u ∧ u.getReg .x2 = 0x18d0

theorem terminal {x : Option Pair} (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (v : Last.Ready s b ra m n) (sel : Last.Pick s m n x)
    (live : Sound entry s 1)
    (read : ∀ i j, TopCombine.First (TopBatch.prepared s) m n i j → Root.Readable s i j) :
    ∃ t k, Steps im s k k t ∧ k ≤ Last.rootCost m n ∧
      Root.Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) ∧ Certified entry ra t := by
  rcases sel with ⟨none,rfl⟩|⟨i,j,hit,rfl⟩
  · obtain ⟨t,run,out⟩ := Root.miss code.batch ret v.toReady none
    exact ⟨t,_,run,by unfold Root.missCost Last.rootCost; omega,out,
      fun ne => (ne out.flag).elim⟩
  · obtain ⟨t,run,out⟩ := Root.accept code.batch ret v.toReady hit (v.aligned i j hit)
    exact ⟨t,_,run,Root.success_le hit,out.toReturned,fun _ => ⟨s,m,n,i,j,out,read i j hit,live.caller,live.stack⟩⟩

theorem last (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (v : Loop.Input g 0x92040 m s) (ctx : Last.Context s g ra 0x1ae7f8 n)
    (bank : Sound entry s 2) (band : Band 2 g) (dest : g.d = 0x1303c0)
    (cap : g.cap = 7183) (rn : n ≤ 7183) (hash : Hash) :
    ∃ t x c, Last.Exit im b ra g m n s t x c ∧ Certified entry ra t ∧ c.steps ≤ cost g + Last.rootCost g.cap n ∧
      FixedSegment im hash (Eq t) s c.blocks (c.steps + 17*c.blocks) := by
  obtain ⟨u,ys,a,o,out,bound,price,path⟩ := batch code pc v hash
  obtain ⟨x,sel⟩ := Last.pick u (survivors ys).length n
  have live := bank.batch band code pc v out
  obtain ⟨t,k,run,le,r,hit⟩ := Checked.terminal code ret (Last.ready v ctx out) sel live
    (fun _ _ first => live.toLive.picked v ctx out dest cap rn first)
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

#print axioms terminal
#print axioms last
end Alias29.U2752.HT3.FixedBatch.Checked
