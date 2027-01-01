import SignLogLowerReturnBuild2752
import SignLogLowerReturnSeek2752
import SignLogHeapStartSeek2752
import SignLogOfferStart2752

/-! The silent setup after the common leaf build. The offer count is
a low word. The upper half of its cell may differ in the two calls. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (Safe Preserved Environment parent slots)
open Alias29.U2752.LogHeap.Logical (Inputs AtSeek Side H₀ startSeek)
open LowerFrames (base length low)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {s t u v a b : MachineState} {h : Hash} {qs : List Query}

theorem Builder.caller (build : Builder h l s t qs) :
    Attached.Route.LowerCall.Preserved s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  obtain ⟨r,lead,built⟩ := build.cut
  constructor
  · intro x safe
    refine (built.fixed x ?_).trans (lead.mem x ?_ ?_)
    · unfold LowerLeaf.All.Protected
      unfold Safe at safe
      omega
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
  · rw [built.fixed _ (by unfold LowerLeaf.All.Protected; decide),
      lead.mem _ (by decide) (by decide)]

theorem installedFrames (ready : LogHeap.Ready l t u) :
    Attached.Route.LowerCall.Preserved t u ∧ BankFrame t u ∧ u.getMem 0x18f8 = t.getMem 0x18f8 ∧
      u.getMem 0xb2000 = t.getMem 0xb2000 ∧ slots u = Offers.credit l := by
  have bound : base (length l + 1) ≤ 0xb2000 := by cases l <;> decide
  refine ⟨?_,?_,ready.mem _ (by decide) (by decide) (.inl (by decide)),
    ready.mem _ (by decide) (by decide) (.inr (by cases l <;> decide)),?_⟩
  · intro q safe
    apply ready.mem
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
    · have start : 0x80000 ≤ base 1 := by decide
      unfold LogHeap.Outside
      unfold Safe at safe
      omega
  · intro q lo _
    apply ready.mem
    · rintro rfl; exact absurd lo (by decide)
    · rintro rfl; exact absurd lo (by decide)
    · exact .inr ⟨by omega,.inr (by omega)⟩
  · change (extractWord32 (u.getMem 0xb2010) 0).toNat = _
    rw [ready.count,low,(WordMem.extractWord32_replaceWord32_same _ _).1]
    cases l <;> rfl

structure SeekEntry (l : Layer) (I : Inputs) (s t u : MachineState) : Prop where
  seek : AtSeek l I H₀ u
  ready : LogHeap.Ready l t u
  env : Environment l u
  frame : Attached.Route.LowerCall.Preserved s u
  banks : BankFrame t u
  pad : u.getMem 0x18f8 = s.getMem 0x18f8
  credit : slots u = Offers.credit l

theorem Builder.setupSeek (build : Builder h l s t qs) (src : Shared l I t)
    (counts : LogCap.HasCounts s) :
    ∃ u j, Prefix image h (stop l) t u j ∧ TracePrefix h (stop l) t u j [] ∧
      j ≤ 10 + (403 + 74 * LowerFrames.length l) ∧ SeekEntry l I s t u := by
  obtain ⟨u,j,path,tr,cap,ready,seek⟩ := startSeek (I := I) h build.resumePC build.stack
    ⟨src.1,src.2.1⟩
  obtain ⟨before,pad⟩ := build.caller
  obtain ⟨afterSetup,banks,pad',link,credit⟩ := installedFrames ready
  have frame := before.trans afterSetup
  exact ⟨u,j,path,tr,cap,seek,ready,
    ⟨ready.state.trans build.stack,link.trans build.link,frame.counts counts⟩,
    frame,banks,pad'.trans pad,credit⟩

theorem CallSide.atSeek (same : CallSide l s v) (left : SeekEntry l I s t u)
    (right : SeekEntry l I v a b) : Side l u b := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨(left.frame _ digit).trans (same.digit.trans (right.frame _ digit).symm),?_,
    (left.frame _ target).trans (same.target.trans (right.frame _ target).symm),
    left.pad.trans (same.pad.trans right.pad.symm),?_⟩
  · rw [left.frame _ tree,right.frame _ tree]
    exact same.shiftedParent
  · apply BitVec.eq_of_toNat_eq
    exact left.credit.trans right.credit.symm

#print axioms Builder.caller
#print axioms installedFrames
#print axioms Builder.setupSeek
#print axioms CallSide.atSeek
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
