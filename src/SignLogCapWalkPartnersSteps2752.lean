import SignLogCapChildRange2752
import SignLogOwnerCallSites2752
import SignLogCapChildAtRow2752

/-! The 13-cycle range and tag setup of a partner scan as installed
`Steps`, not only a `Prefix`, so that a zero-block edge can charge it.
The proofs are those of `partnerDispatch` and `toPartners`, taking the
first component of `slice_run` and of `OwnerWalk.transfer`. See
docs/reduction/Carbon3OwnerWalkLive.md, section 2.3.

Hypotheses: none. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open SignerLog.Scan.PathWindow.OwnerPair (seekSite)
open TopSeek (loc Span ownerCode current limit)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Tree} {s : MachineState}

theorem partnerDispatchSteps (pc : s.pc = loc l.seek 38)
    (valid : Span (s.getReg .x20) 32) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    ∃ u, Steps image s 4 4 u ∧ u.pc = loc l.seek 39 ∧ u.mem = s.mem ∧
      RegsPreserved [.x1,.x21] s u ∧ u.getReg .x21 = TopSeek.label s (s.getReg .x20) := by
  let z := Site.owner l
  let v := z.enter s
  have callPC : s.pc = (Signer.Scan.Stores.Owner.Lazy.siteHeight l).seek + 152 :=
    pc.trans (by cases l <;> rfl)
  have same : Signer.Scan.Stores.Owner.LogRows.scanning
      (Signer.Scan.Stores.Owner.Lazy.siteHeight l) s = v := by
    unfold v z Signer.Scan.Stores.Owner.LogRows.scanning enter
    cases l <;> rfl
  have first : Steps image s 1 1 v :=
    same ▸ Signer.Scan.Stores.Owner.LogRows.call_scan callPC
  have x4 : v.getReg .x4 = s.getReg .x4 := rfl
  have x6 : v.getReg .x6 = s.getReg .x6 := rfl
  have x20 : v.getReg .x20 = s.getReg .x20 := rfl
  have use : accessValid (v.getReg .x20 + 24) 4 = true := by
    rw [x20]
    exact valid.load 24 (by decide) (by decide)
  have code : Scan.Placed (slice 0x3c18 Scan.scanWords) :=
    slice_at (by decide) (by decide) (by decide)
  have free : ∀ t : MachineState, (0x3c18 : Word).toNat ≤ t.pc.toNat →
      t.pc.toNat < (0x3c18 : Word).toNat + 4*Scan.scanWords.length → ¬ ownerStop t := by
    intro t lo hi
    have band := And.intro lo hi
    rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
  have run := Scan.deeper (s := v) code rfl use (by rw [x4,x6]; exact deep)
  have last := (slice_run Scan.scanSite free run).1
  refine ⟨_,first.trans last,?_,rfl,?_,?_⟩
  · change (v.getReg .x1 &&& ~~~1#64) = _
    rw [show v.getReg .x1 = z.callPC + 4 from rfl]
    unfold z
    cases l <;> decide
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [Scan.tagged,v,enter,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr.2)]
  · rw [TopSeek.label,TopSeek.word_eq_getWord32 valid.1]
    rfl

theorem toPartnersSteps (pc : s.pc = loc l.seek 24)
    (mode : s.getReg .x7 = 0) (deep : s.getReg .x4 ≠ s.getReg .x6)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (valid : Span (current s) 32) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = loc l.seek 39 ∧ ToPartners s t := by
  obtain ⟨v,run,next,out⟩ := (seekSite l).shared.range pc p d
  have stop := out.stop
  simp only [TopSeek.rowCost,TopSeek.rowPC,TopSeek.batch,TopSeek.clipped,mode,bne_self_eq_false,
    Bool.false_and,Bool.false_eq_true,if_false] at run next stop
  have old : SignerLog.Scan.Walk.Placed Signer.image (rangeBlocks l) := by
    cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have new : SignerLog.Scan.Walk.Placed image (rangeBlocks l) := by
    cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have check : SignerLog.Scan.OwnerWalk.test (rangeBlocks l) 9 s.pc := by
    rw [pc]; cases l <;> decide +kernel
  have path := (SignerLog.Scan.OwnerWalk.transfer old new check run le_rfl).1
  obtain ⟨t,last,pos,mem,regs,tag⟩ := partnerDispatchSteps next (by rw [out.drawPtr]; exact valid)
    (by rw [out.frame,out.regs .x6 (by decide)]; exact deep)
  refine ⟨t,path.trans last,pos,mem.trans out.mem,?_,(regs _ (by decide)).trans out.frame,
    (regs _ (by decide)).trans out.step,(regs _ (by decide)).trans out.side,
    (regs _ (by decide)).trans out.cursor,(regs _ (by decide)).trans out.drawPtr,?_,
    (regs _ (by decide)).trans stop⟩
  · exact out.regs.trans regs (by decide) (by decide)
  · rw [tag,out.drawPtr,TopSeek.label,TopSeek.word,MachineState.getMem,out.mem]
    rfl

#print axioms partnerDispatchSteps
#print axioms toPartnersSteps
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
