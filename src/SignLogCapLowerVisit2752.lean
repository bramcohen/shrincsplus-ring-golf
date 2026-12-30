import SignLogHeadSeek2752
import SignLogCapLowerChoose2752
import SignRouteOfferLoop

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Stop Again parent)
open Uniform2752.Digest (Place)
open TopSeek (loc Kept Span seekCost root full tip)
open LowerFrames (seekPC)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState}

theorem visit (l : Layer) (pc : s.pc = seekPC l) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps SignerLog.image s (seekCost s) (seekCost s) t ∧
      t.pc = loc (seekPC l) (LowerSeek.seekPC (seekPC l) s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  refine Seek.seek ?_ pc span
  cases l
  · exact .inr ⟨by decide,TopSeek.Deep.window .ht2,CodeAt.sub (Seek.installed .ht2) 1 3 (by decide)⟩
  · exact .inr ⟨by decide,TopSeek.Deep.window .ht1,CodeAt.sub (Seek.installed .ht1) 1 3 (by decide)⟩
  · exact .inl ⟨Seek.installed .ht0,rfl⟩

theorem miss_stop (p : Place) (ctrl : s.getReg .x3 = 0xb2000)
    (pc : s.pc = LogHeads.missPC l) : Stop p l s ∧ ∀ h t, ¬Again h l s t := by
  have diff : s.pc ≠ (parent l).base := by rw [pc]; cases l <;> decide
  exact ⟨⟨ctrl,.inl (pc.trans (by cases l <;> rfl)),fun e => (diff e).elim,
    fun e => (diff e).elim⟩,fun _ _ a => diff a.atOffer⟩

theorem full_exit (pc : s.pc = seekPC l) (span : Span (s.getReg .x4) 64)
    (deep : s.getReg .x4 ≠ s.getReg .x6) (filled : full s = true) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = LogHeads.missPC l ∧ Kept s t := by
  obtain ⟨u,run,here,_,keep⟩ := visit l pc span
  have nr : root s = false := beq_eq_false_iff_ne.mpr deep
  simp only [LowerSeek.seekPC,seekCost,nr,filled,Bool.false_eq_true,if_false,if_true] at run here
  have dest : u.pc = LogHeads.fullPC l := here.trans (by cases l <;> rfl)
  exact ⟨_,run.trans (LogHeads.full dest),rfl,⟨keep.regs,keep.mem⟩⟩

theorem free_visit (pc : s.pc = seekPC l) (span : Span (s.getReg .x4) 64)
    (deep : s.getReg .x4 ≠ s.getReg .x6) (space : full s = false) :
    ∃ t, Steps SignerLog.image s 6 6 t ∧
      t.pc = loc (seekPC l) (if tip s then 65 else 6) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  obtain ⟨u,run,here,ptr,keep⟩ := visit l pc span
  have nr : root s = false := beq_eq_false_iff_ne.mpr deep
  simp only [LowerSeek.seekPC,seekCost,nr,space,Bool.false_eq_true,if_false] at run here
  exact ⟨u,run,here,ptr,keep⟩

#print axioms miss_stop
#print axioms full_exit
#print axioms free_visit
end Alias29.U2752.LogHeap.Meter
