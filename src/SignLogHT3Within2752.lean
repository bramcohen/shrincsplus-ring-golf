import SignHT3LegacyCode2752
import SignLogHT3Bounds2752
import SignLogHT3Builder2752
import HT3Launch2752
import HT3HeapKept
import SignLogHeapBankFrame2752

/-! See docs/reduction/SignLogHT3Bounds2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.FirstEntry (words Stored)
open HT3.Launch (payload_eq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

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

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (BootZero StartupBanks BankFrame startupOfBuilt)

/-- Compare the leaf prefix after restricting back to the legacy image.
The nine port instructions are only used to compare with Built. The
actual continuation starts before them, so it charges them once. -/
theorem banks_at_return {t : MachineState} {h : Hash} {sk : SecretKey}
    (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (z : BootZero s)
    (run : Alias29.U2752.Retained.Trace h s t (4+31165283))
    (ret : t.pc = 0x5808 + 0x10) : StartupBanks t := by
  obtain ⟨v,ports,p⟩ := TopCall.signer.ports ret
  obtain ⟨u,built⟩ := Signer.HT3Coeff.signer pc zero key h
  have eq := (run.trans (Alias29.U2752.Retained.ordinary ports)).unique built.stores.trace
  subst u
  have back : BankFrame v t := by
    intro q lo _
    exact (p.frame q (by rintro rfl; exact absurd lo (by decide))
      (by rintro rfl; exact absurd lo (by decide))).symm
  exact (startupOfBuilt pc zero key z built).move back

theorem bounded_signer_banks {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, Within h s i ∧ LeafMark.Runs .sign h s w i j 380724 ∧
      i ≤ 31226465 ∧ j ≤ 89047877 ∧
      HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w ∧
      (BootZero s → StartupBanks w) := by
  obtain ⟨v,entry,out⟩ := call.call pc
  obtain ⟨front,beginRun⟩ := restrict_run (h := h) (s := s) (t := v) (k := 4) (c := 4) (b := 0)
    (by intro fuel; rw [entry.execute,evalWithAnswerFn_map])
  have index := (out.regs .x11 (by decide)).trans zero
  obtain ⟨t,builder,d⟩ := LeafAll.tree .sign out.pc index (out.seed key) h
  have inner := HT3Builder.within h out.pc index
  have ret : t.pc = 0x5808 + 0x10 := by rw [d.pc,out.ra]; rfl
  obtain ⟨i,j,hi,hj,run⟩ := HT3.FirstEntry.exact_run_frame call ret tip first
  obtain ⟨u,path,here,record,above⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩) (P := fun u a => u.pc = 0x5b40+308 ∧ Stored t u a ∧
      HT3.FirstEntry.AboveRecord t u) run h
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
    saved,v,t,u,x,y,z,d,hx,hy,hz,same,?_,done⟩,?_⟩
  · rw [← same]
    exact record
  · intro boot
    have early := banks_at_return (t := t) (h := h) pc zero key boot
      ⟨_,_,LeafAll.join beginRun builder⟩ ret
    exact early.move (HT3.Launch.bank_first above done)

theorem bounded_signer {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, Within h s i ∧ LeafMark.Runs .sign h s w i j 380724 ∧
      i ≤ 31226465 ∧ j ≤ 89047877 ∧
      HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w := by
  obtain ⟨w,i,j,stay,run,hi,hj,loaded,_⟩ := bounded_signer_banks pc zero key h
  exact ⟨w,i,j,stay,run,hi,hj,loaded⟩

#print axioms banks_at_return
#print axioms bounded_signer_banks
#print axioms bounded_signer

end Alias29.U2752.SignerLog.HT3Clear
