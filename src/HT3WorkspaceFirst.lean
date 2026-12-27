import HT3WorkspaceFrame
import HT3LaunchFirstHeader2752
import HT3LaunchOfficial2752

/-! Align the first pair in the recorded traversal with the executed
right draw and its writes. Carry the resulting caller frame to tip 516. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {m : Mode} {s t u v x z y : MachineState}
  {i j k n c f : Nat}
  {seed : BitVec 128} {ra sp : Word} {a : BitVec 256}

/-- The saved persistent registers let us execute the pair packet
starting at the cut exposed by the first insertion. -/
private theorem firstReady (r : Loaded m h seed ra sp s) (p : FirstPair m s t)
    (d : Matched.Inserted (LeafAll.caller m) t u a 0 1) (f : InsertFrame s u) :
    TopHash.PairReady t := by
  obtain ⟨_,_,w,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  have reg (x : Reg) (hx : x ∈ FirstEntry.persistent) : t.getReg x = w.getReg x := by
    refine Eq.trans ?_ ((f.regs x hx).trans (par.retained x hx))
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (d.regs _ (by decide)).symm
  have port := record.snapshot.ports
  refine ⟨⟨(reg _ (by decide)).trans port.mode, (reg _ (by decide)).trans port.src,
    (reg _ (by decide)).trans port.bytes, (reg _ (by decide)).trans port.dst,
    (reg _ (by decide)).trans port.radix⟩, ?_, ?_, ?_, ?_⟩
  · rw [p.frame,reg .x6 (by decide),record.snapshot.root]; decide
  · rw [p.frame]; constructor <;> decide
  · rw [p.left]; constructor <;> decide
  · rw [p.right]; constructor <;> decide

/-- The next compression happens exactly fourteen instructions later.
This identifies the cut even when the trace only gives a price bound. -/
private theorem pairCut (run : Runs m h s t i j 1) (p : FirstPair m s t)
    (ready : TopHash.PairReady t) :
    ∃ v x, Runs m h s v (i+13) (j+13) 1 ∧ Runs m h s x (i+14) (j+143) 2 := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [p.pc]; cases m <;> rfl
  have call := ready.call code.hash here
  obtain ⟨x,path,_⟩ := TreeLeaf.fixed_prefix (cost := ⟨14,143,1,1⟩)
    (P := fun x a => x = writeHash (TopHash.pairState t _) a) call.sim h
  have hash : Runs m h t x 14 143 1 := path
  exact ⟨_,x,LeafAll.join run (LeafAll.steps call.prep),LeafAll.join run hash⟩

theorem FirstInsertion.callerFrame (ins : FirstInsertion m h s u)
    (r : Loaded m h seed ra sp s) (f : InsertFrame s u) : CallerFrame s u := by
  obtain ⟨t,i,j,run,_,p,_,_,d⟩ := ins.trace
  obtain ⟨w,path,e,ready,_,_,keep⟩ := r.first_table_frame
  obtain ⟨_,_,pre,post⟩ := pairCut run p (firstReady r p d f)
  obtain ⟨_,_,left,right⟩ := pairCut path e ready
  have lt := (between (d := 1) pre right (by decide)).1
  have gt := (between (d := 1) left post (by decide)).1
  have time : 105+i = 115 := by omega
  rw [time] at run
  have same : t = w := congrArg Execution.state ((run 0).symm.trans (path 0))
  have before : CallerFrame s t := by
    rw [same]
    intro q b
    refine keep q (b.frame (by decide)) (b.cursor (by decide)) b.packet ?_
    unfold CallerAddr at b
    omega
  have slot : TopHash.slot t = 0x48f450 := by
    rw [empty_slot d,TopHash.start,f.frame]
    exact f.start
  have out := read_empty d slot p.left p.right (by rw [p.frame]; decide)
  exact before.trans (out.callerFrame p.frame (by decide) (by unfold Group.slotOK; decide))

theorem NextTip.callerFrame (tip : NextTip m h s v) (r : Loaded m h seed ra sp s) :
    CallerFrame s v := by
  obtain ⟨w,up,_,down⟩ := tip.path
  obtain ⟨u,ins,f,_,step⟩ := up.trace
  exact ((ins.callerFrame r f).trans (.step step (by decide))).trans (.descend down)

theorem FourthSeek.callerFrame (tip : FourthSeek m h s y k) (r : Loaded m h seed ra sp s) :
    CallerFrame s y := by
  obtain ⟨v,u,w,i,j,_,_,_,_,third,_,store,_,ret,_,down⟩ := tip.trace
  have save : CallerFrame v u := by
    intro q b
    refine store.keep _ b.packet ?_
    unfold CallerAddr at b
    omega
  have back : CallerFrame u w :=
    fun q b => ret.keep q (b.frame (by decide)) (b.cursor (by decide))
  exact (((third.toNextTip.callerFrame r).trans save).trans back).trans (.descend down)

theorem SecondInsertion.callerFrame (d : SecondInsertion m h s v t u) : CallerFrame v u := by
  intro q b
  refine d.keep _ ⟨b.packet,?_,b.frame (by decide),b.cursor (by decide)⟩ (b.frame (by decide)) ?_ <;>
    unfold CallerAddr at b <;> omega

theorem FifthSeek.callerFrame (tip : FifthSeek m h s t u z) : CallerFrame u z := by
  obtain ⟨w,x,y,a,b,_,ins,_,step,_,_,_,_,_,_,down,_⟩ := tip.trace
  have up := ins.join.callerFrame (by decide) (by unfold Group.slotOK; decide)
  exact (up.trans (.step step (by decide))).trans (.descend down)

#print axioms FirstInsertion.callerFrame
#print axioms NextTip.callerFrame
#print axioms FourthSeek.callerFrame
#print axioms SecondInsertion.callerFrame
#print axioms FifthSeek.callerFrame
end Alias29.U2752.HT3.Launch
