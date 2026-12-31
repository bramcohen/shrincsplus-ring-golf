import SignLogCapLowerFields2752
import SignLogCapLowerDeepSave2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)
open TopHash (Space slot start parent)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2700000

variable {l : Layer} {s t : MachineState} {m n : Nat}

private theorem of_regs (h : HT3.Matched.Table s n m)
    (cur : t.getReg .x16 = start s) (dst : t.getReg .x8 = slot s)
    (frame : t.getReg .x4 = s.getReg .x4) : TopTwins.Layout t n := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [cur]; exact h.aligned
  · rw [cur,dst]; exact h.count
  · rw [dst]; exact h.space.dest.hi
  · rw [frame]; exact h.space.nodeFrame.align
  · rw [frame,cur]
    exact (Nat.add_le_add (Nat.le_refl _) (show 8 ≤ 64 by decide)).trans h.before

theorem layout (l : Layer) (h : HT3.Matched.Table s n m) :
    TopTwins.Layout (resumed l (pending l s)) n := by
  have cur : (resumed l (pending l s)).getReg .x16 = start s := (node l h.space).1
  have dst : (resumed l (pending l s)).getReg .x8 = slot s := rfl
  have frame : (resumed l (pending l s)).getReg .x4 = s.getReg .x4 := rfl
  exact of_regs h cur dst frame

theorem moved (h : HT3.Matched.Table s n m) (f : TopHash.Frame s t) :
    HT3.Matched.Table t n m := by
  obtain ⟨space,pos,md⟩ := h.space.move f
  have reg := f.regs .x4 (by decide)
  have eq : start t = start s := by
    rw [start,start,reg,f.mem _ (.inr h.space.nodeFrame.lo)]
  exact ⟨space,by rw [reg,eq]; exact h.before,by rw [eq]; exact h.aligned,
    by rw [eq,pos]; exact h.count,h.fit,md.trans h.modEq⟩

theorem stored_deep (l : Layer) (h : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (deep : parent s ≠ s.getReg .x6) :
    ∃ t k, Steps SignerLog.image (pending l s) k k t ∧ k ≤ 7*n + 10 ∧
      Scanned (seekPC l) (matched l) (resumed l (pending l s)) t n := by
  refine deep_save (l := l) (s := pending l s) rfl h.space.nodeFrame ?_ zero (layout l h)
  rw [(node l h.space).2]
  exact deep

#print axioms layout
#print axioms moved
#print axioms stored_deep
end Alias29.U2752.OwnerMatched.Meter
