import SignLogRetainedLast2752
import SignLogA5Startup2752

/-! See SignLogRetainedWalk2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogCap (bothRun)
open Alias29.U2752.LogCap.BootProof
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch)

variable {r t u b d w : MachineState} {h : Hash}

theorem sameCopy (a : Signer.Scan.SavedPath.Data t b) (c : Signer.Scan.SavedPath.Data u b)
    (e : Signer.Scan.SavedPath.Data u d) : Signer.Scan.SavedPath.Data t d := by
  refine ⟨?_,e.table⟩
  intro i lo hi
  have x := a.saved i lo hi
  have y := c.saved i lo hi
  have z := e.saved i lo hi
  exact ⟨z.low.trans (y.low.symm.trans x.low),z.high.trans (y.high.symm.trans x.high),
    z.links,fun leaf => (z.leaf leaf).trans ((y.leaf leaf).symm.trans (x.leaf leaf))⟩

theorem WalkReturn.children (walk : WalkReturn h r t) (hit : t.getReg .x10 ≠ 0)
    (a : Inventory t) :
    InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18) ∧ Paired t := by
  rcases walk.2.2.2 hit with ⟨v,out,_,tags,_,left,right⟩ | ⟨s,m,n,i,j,_,rows,out⟩
  · unfold Paired
    rw [out.regs .x17 (by decide),out.regs .x18 (by decide)]
    refine ⟨inList_congr out.mem left,inList_congr out.mem right,?_⟩
    simpa only [Paired,TopSeek.label,TopSeek.word,MachineState.getMem,out.mem] using tags
  · have before := a.congr out.mem.symm
    have left := rows.1 (before.outputs 2 le_rfl (by decide)) i out.first.left
    have right := rows.2 (before.outputs 3 (by decide) (by decide)) j out.first.right
    have al := (InList.source (j := 2) before.lists le_rfl (by decide) left).align
    have ar := (InList.source (j := 3) before.lists (by decide) (by decide) right).align
    unfold Paired
    rw [out.x17,out.x18]
    refine ⟨inList_congr out.mem left,inList_congr out.mem right,?_⟩
    rw [TopSeek.label,TopSeek.label,TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 ar]
    have eq : TopCombine.read (TopBatch.prepared s) (HT3.Root.left s i + 24) =
        TopCombine.read (TopBatch.prepared s) (HT3.Root.right s j + 24) := out.first.hit
    have mem : (TopBatch.prepared s).mem = s.mem := rfl
    change TopCombine.read t (HT3.Root.left s i + 24) = TopCombine.read t (HT3.Root.right s j + 24)
    have read (p : Word) : TopCombine.read t p = TopCombine.read (TopBatch.prepared s) p := by
      simp only [TopCombine.read,MachineState.getWord32,MachineState.getMem,out.mem,mem]
    exact (read _).trans (eq.trans (read _).symm)

structure WalkCopy (h : Hash) (r t d : MachineState) : Prop where
  walk : WalkReturn h r t
  hit : t.getReg .x10 ≠ 0
  saved : Signer.Scan.SavedPath.Data t d
  inventory : Inventory t
  paired : Paired t
  source : ∀ j, 2 ≤ j → j < 824 → InList t j (Signer.SaveTop.source t j)

theorem walkCopy {x : Paid} (launch : Launch x d w) :
    ∃ r t, FirstSeek x.sk x.m x.h r ∧
      HT3Clear.TopStart x.h (x.sk.extractLsb' 128 128) r ∧ WalkCopy x.h r t d ∧
      Alias29.U2752.Retained.Kept r x.tree := by
  obtain ⟨old,_,_,_⟩ := x.returned.boot
  obtain ⟨r,t,n,first,top,walk,cap,path,_⟩ := jointReturnTop x.sk x.m x.h
  have pre := ((enter_quiet x.sk x.m).sound x.h).1.trans path
  have limit : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
  have hit : t.getReg .x10 ≠ 0 :=
    fun bad => missExcludesBoot pre (by omega) walk.2.1 bad old.pc
  obtain ⟨chosen,log,words,span,_⟩ := jointHit x.sk x.m x.h r t n first walk cap path hit
  obtain ⟨u,j,bound,post,_,frame,_⟩ :=
    from_choice (input := (x.sk,x.m)) x.h chosen rfl log words span
  have run := (pre.trans ((leave_quiet walk.2.1 hit).sound x.h).1).trans post
  have done : either u := .inl frame.pc
  have reached := run.finish (.inl done) (show 4+n+1+(j+3619) ≤ CYCLE_LIMIT by omega)
  have state : (evalWithAnswerFn x.h (bothRun x.sk x.m)).1 = u := congrArg Prod.fst reached
  have base := old.path
  rw [state] at base
  have saved := sameCopy frame.path base (launch.hit.saved x.scan.carry.path)
  have inv := walk.1.inventory installedBatchInsertion (initialInventory first.loaded)
  obtain ⟨left,right,tags⟩ := walk.children hit inv
  have ht := keptChoice (sk := x.sk) (m := x.m) chosen (by omega : n ≤ 4416094483) path walk.2.1 hit
  have atBoot := x.returned.keptBoot
  have toT := walk.1.writes.fromSeek first.loaded
  exact ⟨r,t,first,top,⟨walk,hit,saved,inv,tags,source_mem inv.records left right⟩,
    toT.kept.trans fun i hi => (atBoot i hi).symm.trans (ht i hi)⟩

#print axioms sameCopy
#print axioms WalkReturn.children
#print axioms walkCopy
end Alias29.U2752.SignerLog.HT3Walk
end
