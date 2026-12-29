import SignLogSlice2752
import SignLowerFrames

/-! See docs/reduction/SignLogInstaller2752.md. -/
namespace Alias29.U2752.LogHeap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek
open LowerSeek (fullIndex)
variable {base : Word} {s : MachineState} {im : Image} {i n : Nat} {r : Result}

private theorem run (mid : CodeAt im base middleCode)
    (exec : symRun {} (LowerSeek.slice i n) 0x1000 n = some r)
    (indep : allPcIndep (LowerSeek.slice i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) :=
  symRun_reloc exec indep (CodeAt.sub mid i n bound) s pc valid

theorem seek (site : CodeAt im base code ∧ base = 0x3954 ∨
    base ≠ 0x3954 ∧ CodeAt im base middleCode) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (seekCost s) (seekCost s) t ∧ t.pc = loc base (LowerSeek.seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  rcases site with ⟨ht0,rfl⟩ | ⟨ne,mid⟩
  · exact TopSeek.seek ht0 pc span
  have shared : Shared im base := .inr (.inr mid)
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := shared.segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,LowerSeek.seekPC,hr,if_true] at ap ⊢
    exact ⟨a,start,ap,rfl,ka⟩
  simp only [seekCost,LowerSeek.seekPC,if_neg hr,fullIndex,if_neg ne] at ap ⊢
  let b := out base 1 LowerSeek.room.res a
  have test : Steps im a 3 3 b := run mid LowerSeek.room rfl (by decide) ap (by
    simp only [Result.obligs,LowerSeek.room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 175 else 4) :=
    branch 0x12b8 0x100c (by
      simp only [LowerSeek.room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,start.trans test,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have last := shared.segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(start.trans test).trans last,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩


open LowerFrames (choose)
open SignerLog.Scan.PathWindow (slice slice_at)

def words (l : Layer) := choose l code middleCode middleCode
def block (l : Layer) := slice (LowerFrames.seekPC l) (words l)

theorem placed (l : Layer) : CodeAt (block l) (LowerFrames.seekPC l) (words l) :=
  slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)

theorem installed (l : Layer) : CodeAt SignerLog.image (LowerFrames.seekPC l) (words l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem shared (l : Layer) : Shared (block l) (LowerFrames.seekPC l) := by
  cases l
  · exact .inr (.inr (placed .ht2))
  · exact .inr (.inr (placed .ht1))
  · exact .inl (placed .ht0)

theorem visit (l : Layer) (pc : s.pc = LowerFrames.seekPC l) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps (block l) s (seekCost s) (seekCost s) t ∧
      t.pc = loc (LowerFrames.seekPC l) (LowerSeek.seekPC (LowerFrames.seekPC l) s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  refine Alias29.U2752.LogHeap.Seek.seek ?_ pc span
  cases l
  · exact .inr ⟨by decide,placed .ht2⟩
  · exact .inr ⟨by decide,placed .ht1⟩
  · exact .inl ⟨placed .ht0,rfl⟩

end Alias29.U2752.LogHeap.Seek
