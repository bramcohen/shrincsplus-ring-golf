import HT3LaunchGroupFour2752
import HT3LaunchGroupCompare2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def slots129 : Addresses :=
  ⟨0x4bc0f0,0x4bc258,0x4bc3c0,0x4bc528,0x48fba0,0x48ff48,0x3c5790⟩

theorem layout129 : groupOK changes516 129 slots129 16 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (unfold pairOK; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩)
  all_goals
    try simp only [canCross,tipAt,emptyAt,slotOK,survives,openRow,untouched,Fits,
      List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel

theorem run129 (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x, Runs m h v x 639 1668 7 ∧ FourRun m h s v x changes516 129 slots129 16 :=
  run_four a.toSeeking root layout129

structure Ready64 (m : Mode) (h : Hash) (s t u v x : MachineState) : Prop where
  seek : FifthSeek m h s t u v
  run : Runs m h v x 639 1668 7
  group : FourRun m h s v x changes516 129 slots129 16
  pending : Waiting x 64 0x3c3030 (label v 0x3c3030)
  records : ∃ w a b c, Insert128 m h s t u w a ∧
    LazyJoin m h b c x (addr 129) (addr 64) 0x3c5790 0x48fba0 0x48ff48 16 ∧
    JoinedRecord x 0x3c3030 0x48f450 0x48f7f8 (parentAnswer h w) 16 ∧
    JoinedRecord x 0x3c5790 0x48fba0 0x48ff48 (parentAnswer h c) 16

theorem ready64 (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x, Ready64 m h s t u v x := by
  obtain ⟨z,run,g⟩ := run129 a root
  have source : Waiting v 64 0x3c3030 (label v 0x3c3030) :=
    ⟨a.step64,a.start,rfl,by unfold slotOK; decide⟩
  have pending := source.move g.preserved (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide)
  obtain ⟨w,x,_,_,_,_,earlier,_,_,_,_,_,_,_,_,_,left⟩ := a.trace
  obtain ⟨_,_,_,b,c,_,_,_,_,_,_,_,_,_,_,last⟩ := g.trace
  refine ⟨z,a,run,g,pending,w,x,b,c,earlier,last,left.move ?_,last.update.record⟩
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> exact g.preserved.keep _ (by decide) (by decide) (by decide)
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {h : Hash} {s t u v x z : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def writes64 := (addr 64 + 24) :: (groupWrites 129 ++ changes516)

structure Decision64 (m : Mode) (h : Hash) (s t u v x z : MachineState) : Prop where
  before : Ready64 m h s t u v x
  steps : Steps m.image x 25 25 z
  compared : Compared m x z 64 0x3c3030 0x3c5790
  live : LiveHeap s z writes64
  marks : ∀ q, Retained.Bank q → z.getMem q = v.getMem q

theorem decide64 (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x z, Runs m h v z 664 1693 7 ∧ Decision64 m h s t u v x z := by
  obtain ⟨x,ready⟩ := ready64 a root
  obtain ⟨z,steps,c⟩ := ready.group.compare (j := 64) ready.pending (by decide)
  have live := ready.group.live
  refine ⟨x,z,LeafAll.join ready.run (LeafAll.steps steps),ready,steps,c,
    ⟨(c.keep _ (by decide)).trans live.tree,?_,?_⟩,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact c.regs _ (by decide)
  · intro q lo hi skip
    simp only [writes64,List.mem_cons,not_or] at skip
    exact (c.keep q skip.1).trans (live.keep q lo hi skip.2)
  · intro q bank
    exact (c.keep q (by rintro rfl; exact absurd bank.1 (by decide))).trans
      (ready.group.preserved.marks q bank)

def replyLabel (a : BitVec 256) := a.toNat % 2^120 % 16

private theorem stored_label {l r d : Word} {a : BitVec 256} (record : JoinedRecord x d l r a 16) :
    (label x d).toNat = replyLabel a := by
  change ((extractWord32 (x.getMem (d+24)) 0).zeroExtend 64).toNat = _
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact record.label

theorem Decision64.outcome (d : Decision64 m h s t u v x z) :
    ∃ w a b c, Insert128 m h s t u w a ∧
      LazyJoin m h b c x (addr 129) (addr 64) 0x3c5790 0x48fba0 0x48ff48 16 ∧
      JoinedRecord z 0x3c3030 0x48f450 0x48f7f8 (parentAnswer h w) 16 ∧
      JoinedRecord z 0x3c5790 0x48fba0 0x48ff48 (parentAnswer h c) 16 ∧
      ((replyLabel (parentAnswer h w) = replyLabel (parentAnswer h c) ∧
        z.pc = loc (seek m) 99 ∧ z.getReg .x17 = 0x3c3030 ∧ z.getReg .x18 = 0x3c5790 ∧
        word z (addr 64) 24 = 1 ∧ word z (addr 64) 28 = 0x3c3050) ∨
       (replyLabel (parentAnswer h w) ≠ replyLabel (parentAnswer h c) ∧
        z.pc = seek m ∧ word z (addr 64) 24 = 2 ∧ word z (addr 64) 28 = 0)) := by
  obtain ⟨w,a,b,c,first,last,left,right⟩ := d.before.records
  have cmp := d.compared
  refine ⟨w,a,b,c,first,last,left.move ?_,right.move ?_,?_⟩
  · intro q hq
    exact cmp.keep q (by rintro rfl; exact absurd hq (by decide))
  · intro q hq
    exact cmp.keep q (by rintro rfl; exact absurd hq (by decide))
  · rw [← stored_label left,← stored_label right]
    rcases cmp.outcome with ⟨eq,pair,step⟩ | ⟨ne,pc,step,cur⟩
    · exact .inl ⟨congrArg BitVec.toNat eq.symm,pair.pc,pair.left,pair.right,step,pair.cursor⟩
    · exact .inr ⟨fun e => ne (BitVec.eq_of_toNat_eq e.symm),pc,step,cur⟩
end
#print axioms decide64
#print axioms Decision64.outcome
end Alias29.U2752.HT3.Launch.Group
