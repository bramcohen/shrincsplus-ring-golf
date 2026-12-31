import SignCounts2752
import SignLogBankSteps2752
import SignLogHT3Within2752
import SignLogTraversalBanks2752
import SignTopTokens
import SignLogRetainedBankBase2752
import SignLogA5SeekCalls2752
import SignLogBootComplete2752

/-! Joint caller and startup intervals. See SignLogA5Startup2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.FirstEntry (words Stored)
open HT3.Launch (payload_eq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace JointRun

private theorem call : TopCall.Code restricted 0x5808 :=
  ⟨restrict_code TopCall.signer.enter (by decide) (by decide),
   restrict_code TopCall.signer.exit (by decide) (by decide)⟩

private theorem seek : CodeAt restricted 0x5a3c TopSeek.code :=
  restrict_code TopSeek.signer (by decide) (by decide)

private theorem twins : CodeAt restricted 0x5c74 TopTwins.code :=
  restrict_code (show CodeAt Signer.image 0x5c74 TopTwins.code from TopTwins.signerLegacy)
    (by decide) (by decide)

private theorem tip : CodeAt restricted 0x5b40 TopHash.code :=
  restrict_code (show CodeAt Signer.image 0x5b40 TopHash.code from TopHash.signerLegacy)
    (by decide) (by decide)

variable {s : MachineState}

private theorem first (pc : s.pc = 0x583c) :
    ∃ v k z, Steps restricted s k z v ∧ k ≤ z ∧ z ≤ 61078 ∧ HT3.Frames.First 0x5b40 s v := by
  have code := restrict_code HT3.Frames.signer_at (by decide) (by decide)
  obtain ⟨t,k,z,setup,kz,cost,e⟩ := HT3.Frames.run code pc
  obtain ⟨v,run,here,ptr,keep⟩ := HT3.Frames.firstTip seek e rfl
  exact ⟨v,_,_,setup.trans run,by omega,by omega,here,ptr,
    (keep.regs _ (by decide)).trans e.start,(keep.regs _ (by decide)).trans e.batch,
    (keep.regs _ (by decide)).trans e.saved,(keep.regs _ (by decide)).trans e.radix,
    (keep.regs _ (by decide)).trans e.last,
    e.kept.trans keep.regs (fun _ hr => List.mem_append_left _ hr)
      (fun _ hr => List.mem_append_right _ hr),HT3.Frames.Heap.kept e keep⟩

end JointRun

open JointRun
variable {s : MachineState}

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (BootZero StartupBanks)

structure TopStart (h : Hash) (seed : BitVec 128) (r : MachineState) : Prop where
  tree : r.getMem 0x2008 = 0
  opening : ∃ t u, Stored t u (h (TopHash.packet (words t))) ∧
    HT3.FirstEntry.Parent u r ∧ HT3.FirstEntry.BelowHeap t u ∧ t.getMem 0xb2008 = 0
  builder : ∃ s t, LeafAll.Returned .sign h seed s t ∧ Alias29.U2752.Retained.Kept t r ∧
    ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0x92000 → r.getMem q = t.getMem q

theorem boundedJoint {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, Within h s i ∧ LeafMark.Runs .sign h s w i j 380724 ∧
      i ≤ 31226465 ∧ j ≤ 89047877 ∧
      HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w ∧
      BootCaller s w ∧ TopStart h (sk.extractLsb' 128 128) w ∧ (BootZero s → StartupBanks w) ∧ CommonPrefix h s w i := by
  obtain ⟨v,entry,out⟩ := call.call pc
  obtain ⟨front,beginRun⟩ := restrict_run (h := h) (s := s) (t := v) (k := 4) (c := 4) (b := 0)
    (by intro fuel; rw [entry.execute,evalWithAnswerFn_map])
  have index := (out.regs .x11 (by decide)).trans zero
  obtain ⟨t,builder,d⟩ := LeafAll.tree .sign out.pc index (out.seed key) h
  have inner := HT3Builder.within h out.pc index
  have ret : t.pc = 0x5808 + 0x10 := by rw [d.pc,out.ra]; rfl
  obtain ⟨i,j,hi,hj,run⟩ := HT3.FirstEntry.exact_run_index call ret tip first
  obtain ⟨u,path,here,record,above,below,tree,_⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩) (P := fun u a => u.pc = 0x5b40+308 ∧ Stored t u a ∧
      HT3.FirstEntry.AboveRecord t u ∧ HT3.FirstEntry.BelowHeap t u ∧
        u.getMem 0x2008 = t.getMem 0xb2008 ∧ u.getMem 0xb2008 = t.getMem 0xb2008) run h
  obtain ⟨w,k,last,le,atSeek,done⟩ :=
    HT3.FirstEntry.resume twins seek rfl here record
  obtain ⟨back,post⟩ := restrict_run (h := h) (s := t) (t := u) (k := i) (c := j) (b := 1) path
  obtain ⟨tail,finish⟩ := restrict_run (h := h) (s := u) (t := w) (k := k) (c := k) (b := 0)
    (by intro fuel; rw [last.execute,evalWithAnswerFn_map])
  obtain ⟨x,y,z,hx,hy,hz,same⟩ := payload_eq d (out.index.trans zero)
  have saved := (done.keep 0xb2000 (by decide) (by decide)).trans
    (record.link.trans (d.saved.1.trans out.saved))
  refine ⟨w,4+31165283+(i+k),4+88986548+(j+k),
    (front.join beginRun inner).join (LeafAll.join beginRun builder) (back.join post tail),
    LeafAll.join (LeafAll.join beginRun builder) (LeafAll.join post finish),
    by omega,by omega,⟨atSeek,done.stack.trans (record.stack.trans (d.stack.trans (out.regs _ (by decide)))),
    saved,v,t,u,x,y,z,d,hx,hy,hz,same,?_,done⟩,?_,?_,?_,?_⟩
  · rw [← same]
    exact record
  · intro q safe
    apply Eq.trans _ (LeafAll.call_caller out d safe)
    apply HT3.Launch.CallerFrame.firstSeek above below done
    unfold BootSafe at safe
    unfold HT3.Launch.CallerAddr
    omega
  · refine ⟨(done.keep 0x2008 (by decide) (by decide)).trans
      (tree.trans (d.saved.2.trans (out.index.trans zero))),
      ⟨t,u,record,done,below,d.saved.2.trans (out.index.trans zero)⟩,v,t,d,(HT3.Launch.bank_first above done).kept,?_⟩
    intro q lo hi
    apply Eq.trans _ (below q (.inr (by omega)))
    apply done.keep
    · rintro rfl
      exact absurd hi (by decide)
    · rintro rfl
      exact absurd hi (by decide)
  · intro boot
    have early := banks_at_return (t := t) (h := h) pc zero key boot
      ⟨_,_,LeafAll.join beginRun builder⟩ ret
    exact early.move (HT3.Launch.bank_first above done)
  · have leaf := commonBuilder (sk := sk) d inner builder rfl
    have recordPath := commonRecord (n := i) (c := j) (s := t) (t := u) (h := h)
      (P := fun u a => u.pc = 0x5b40+308 ∧ Stored t u a ∧
        HT3.FirstEntry.AboveRecord t u ∧ HT3.FirstEntry.BelowHeap t u ∧
        u.getMem 0x2008 = t.getMem 0xb2008 ∧ u.getMem 0xb2008 = t.getMem 0xb2008) run path
    exact ((commonSteps entry).trans leaf).trans (recordPath.trans (commonSteps last))

#print axioms boundedJoint
end Alias29.U2752.SignerLog.HT3Clear
