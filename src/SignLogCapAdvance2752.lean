import SignLogCapBucketRun2752
import TopSeekPartner

/-! See docs/reduction/SignLogCapAdvance2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {z : Site} {s t : MachineState} {ps : List Word} {d : Word}
    {y : RowLabel} {b : Bool}

private theorem advance (z : Site) (h : Hash) (pc : s.pc = loc z.seek 51)
    (valid : Span (s.getReg .x4) 64) :
    ∃ t, Prefix image h z.cut s t 4 ∧ t.pc = z.seek ∧ Write s t (incWord s) := by
  have site : CodeAt image (loc z.seek 51) (part 51 4) := by
    cases z with
    | lower l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | owner l => cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have quiet : ∀ u : MachineState, (loc z.seek 51).toNat ≤ u.pc.toNat →
      u.pc.toNat < (loc z.seek 51).toNat + 4 * (part 51 4).length → ¬ z.cut u := by
    intro u lo hi
    have band := And.intro lo hi
    cases z with
    | lower l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
    | owner l => rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have code : CodeAt (slice (loc z.seek 51) (part 51 4)) (loc z.seek 51) (part 51 4) := by
    apply slice_at <;> cases z with
    | lower l => cases l <;> decide
    | owner l => cases l <;> decide
  have run := symRun_reloc increment (by decide) code s pc (by
    simp only [Result.obligs, increment.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨valid.load 28 (by decide) (by decide), valid.1, valid.load 24 (by decide) (by decide)⟩)
  have back : (out z.seek 51 increment.res s).pc = loc z.seek 0 :=
    TopSeek.dest (x := 0xf34) rfl (by decide)
  rw [loc,Nat.mul_zero,BitVec.add_zero] at back
  have mem (a : Word) : (out z.seek 51 increment.res s).getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  refine ⟨out z.seek 51 increment.res s,((slice_run site quiet run).2.sound h).1,
    back,SymState.regsPreserved (st := increment.res.st) (by decide) s _,rfl,?_,?_⟩
  · rw [mem,if_pos rfl]
  · intro a ne
    rw [mem,if_neg ne]

structure Advanced (z : Site) (s t : MachineState) : Prop where
  pc : t.pc = z.seek
  regs : RegsPreserved (.x1 :: TopSeek.scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  index : s.getReg .x13 = TopSeek.field s 24
  stored : t.getMem (stateAddr s) = incWord s
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

theorem AtScan.empty (a : AtScan z s b y ps d []) (h : Hash) :
    ∃ t n, Prefix image h z.cut s t n ∧ n ≤ 18 ∧ Advanced z s t := by
  have clearCut : Clear z.cut := by
    cases z with
    | lower l => exact clear_lower l
    | owner l => exact clear_owner
  obtain ⟨v,k,path,limit,res,pc,mem⟩ :=
    drained clearCut h a.loaded.layout a.loaded.bucket
  have here : v.pc = loc z.seek 51 := by
    rw [pc]
    change ((z.callPC + 4 + 48) &&& ~~~(1 : Word)) = loc z.seek 51
    cases z with
    | lower l => cases l <;> decide
    | owner l => cases l <;> decide
  have node : v.getReg .x4 = s.getReg .x4 := res.regs .x4 (by decide)
  have stepEq : v.getReg .x13 = s.getReg .x13 := res.regs .x13 (by decide)
  have same : v.mem = s.mem := mem
  have atRoot : stateAddr v = stateAddr s := congrArg (· + 24) node
  obtain ⟨t,run,back,write⟩ := advance z h here (by rw [node]; exact a.row.span)
  refine ⟨t,1+k+4,((call h a.loaded.pc).trans path).trans run,by omega,
    back,?_,write.frame.trans node,a.index,?_,?_⟩
  · have first : RegsPreserved (.x1 :: TopSeek.scratch) s v := by
      intro r hr
      cases r <;> first | exact absurd hr (by decide) | exact res.regs _ (by decide)
    exact first.trans write.regs (fun _ e => e) (fun _ e => List.mem_cons_of_mem _ e)
  · have stored := write.stored
    simp only [incWord,atRoot,stepEq,MachineState.getMem,same] at stored
    exact stored
  · intro q ne
    exact (write.keep q (by rw [atRoot]; exact ne)).trans (congrFun same q)

end Alias29.U2752.LogHeads.Bucket.Site
