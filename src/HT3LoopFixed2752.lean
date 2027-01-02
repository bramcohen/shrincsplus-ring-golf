import HT3LoopFull2752
import LeafAllChain
import TreeLeafFixed2752

namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small read_congr completed filterCost)
open TopBatch.Next (Ready Cursor turns preserve Action)
open TopCombine (loc)
open LeafMark (Mode Runs)
set_option maxRecDepth 7500
set_option maxHeartbeats 1600000

variable {mode : Mode} {hash : Hash} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys : Items}

private def Fixed (mode : Mode) (hash : Hash) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) : Prop :=
  ∃ t ys c, Post mode.image b g p m n fuel s xs t ys c ∧
    Runs mode hash s t c.steps c.cycles c.blocks

private theorem finish_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    Fixed mode hash b g p m n fuel s xs := by
  obtain ⟨t,run,_,_,post⟩ := finish_post code pc v fields fuel
  exact ⟨t,xs,_,post,LeafAll.steps run⟩

private theorem advance_fixed (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps mode.image s k k u) (le : k ≤ 7*g.r+16) (action : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s u) (frame : Keep g s u)
    (cont : Fixed mode hash b g p m n fuel u ys) : Fixed mode hash b g p m n (fuel+1) s xs := by
  obtain ⟨t,zs,c,out,tail⟩ := cont
  exact ⟨t,zs,_,out.of_turn pc v run le action regs frame,LeafAll.join (LeafAll.steps run) tail⟩

private theorem issue_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 240)
    (pair : TopHash.PairReady s) (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Fixed mode hash b g p m (n+1) fuel u ys) :
    Fixed mode hash b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let a := hash (TopHash.packet (TopHash.pairWords s))
  obtain ⟨_,path,rfl⟩ := TreeLeaf.fixed_prefix (cost := ⟨14,143,1,1⟩)
    (P := fun t x => t = writeHash (TopHash.pairState s (loc b 206)) x) call.sim hash
  obtain ⟨u,k,st,le,saved,cost⟩ := reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := updated h v saved
  have after : Fixed mode hash b g p m (n+1) fuel u (refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact finish_fixed code next ready fields fuel
  obtain ⟨t,ys,c,out,tail⟩ := after
  exact ⟨t,ys,_,out.of_insert pc v pair call frame st le saved cost,
    LeafAll.join path (LeafAll.join (LeafAll.steps st) tail)⟩

private theorem run_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Fixed mode hash b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero => have := v.cur.col; unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := step code pc h v
    refine advance_fixed pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact finish_fixed code here ready fields fuel
    | request here pair live right _ =>
      have := TopBatch.Next.next_col (i := i) right
      exact issue_fixed code here pair h live (fun _ _ next cur => ih next cur (by omega))

theorem full_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 300)
    (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch mode.image b g p m s t ys c ∧ Runs mode hash s t c.steps c.cycles c.blocks := by
  obtain ⟨u,st,regs,mem,hstep⟩ := h.setup_step code pc
  have hfix : Fixed mode hash b g p m g.r (comparisons g) u [] := by
    rcases hstep with ⟨next,first,turns0⟩ | ⟨next,buf,flds⟩
    · exact run_fixed code next h.toBounds first turns0.le
    · exact finish_fixed code next buf flds _
  obtain ⟨t,ys,c,out,tail⟩ := hfix
  exact ⟨t,ys,_,out.toBatch h st regs mem,LeafAll.join (LeafAll.steps st) tail⟩

theorem keygen_fixed (pc : s.pc = 0x15f8) (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch Keygen.Image2752.image 0x1148 g p m s t ys c ∧
      Runs .keygen hash s t c.steps c.cycles c.blocks :=
  full_fixed (mode := .keygen) Matched.keygen pc h hash

theorem signer_fixed (pc : s.pc = 0x5cb8) (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch Signer.image 0x5808 g p m s t ys c ∧
      Runs .sign hash s t c.steps c.cycles c.blocks :=
  full_fixed (mode := .sign) Matched.signer pc h hash

#print axioms full_fixed
#print axioms keygen_fixed
#print axioms signer_fixed
end Alias29.U2752.HT3.Loop
