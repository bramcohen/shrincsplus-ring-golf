import SignLogSlice2752
import SignLowerFrames

/-! See docs/reduction/SignLogHeadSeek2752.md. -/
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


open LowerFrames (choose)
open SignerLog.Scan.PathWindow (slice slice_at)

def words (l : Layer) :=
  (choose l code middleCode middleCode).set 38 (choose l 0x22c000ef 0xf58ff0ef 0xc55fe0ef)
def block (l : Layer) := slice (LowerFrames.seekPC l) (words l)

theorem placed (l : Layer) : CodeAt (block l) (LowerFrames.seekPC l) (words l) :=
  slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)

theorem installed (l : Layer) : CodeAt SignerLog.image (LowerFrames.seekPC l) (words l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def Window (im : Image) (base : Word) : Prop := ∃ l, CodeAt im base (words l)

theorem shared (l : Layer) : Window (block l) (LowerFrames.seekPC l) := ⟨l,placed l⟩

theorem Window.segment (c : Window im base)
    (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 65)
    (same : ∀ l, ((words l).drop i).take n = part i n)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) := by
  obtain ⟨l,h⟩ := c
  have len : (words l).length = 65 := by cases l <;> rfl
  have atCode : CodeAt im (loc base i) (part i n) := by
    rw [← same l]
    exact CodeAt.sub h i n (by omega)
  exact symRun_reloc run indep atCode s pc valid

private theorem top (c : CodeAt im base (words .ht0))
    (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 65)
    (same : ((words .ht0).drop i).take n = part i n)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) := by
  have mid : CodeAt im (loc base i) (part i n) := by
    rw [← same]
    exact CodeAt.sub c i n bound
  exact symRun_reloc run indep mid s pc valid

private theorem topSeek (c : CodeAt im base (words .ht0)) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (seekCost s) (seekCost s) t ∧ t.pc = loc base (seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have first : Steps im s 1 1 a :=
    top c rootTest rfl (by decide) rfl (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  by_cases hr : root s = true
  · rw [seekCost, seekPC, if_pos hr, if_pos hr]
    rw [if_pos hr] at ap
    exact ⟨a, first, ap, rfl, kept rfl rfl⟩
  rw [if_neg hr] at ap
  rw [seekCost, seekPC, if_neg hr, if_neg hr]
  let b := out base 1 roomTest.res a
  have second : Steps im a 3 3 b := top c roomTest rfl (by decide) rfl ap (by
    simp only [Result.obligs, roomTest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 8 (by decide) (by decide), span.1, span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 159 else 4) :=
    branch 0x1278 0x100c (by
      simp only [roomTest.res, E.eval, CmpOp.eval, UnOp.eval, LoadKind.fromWord,
        full, field, word, show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero]
      rfl) (by decide) (by decide)
  have keepB : Kept s b := (show Kept s a from kept rfl rfl).trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf, if_pos hf]
    rw [if_pos hf] at bp
    exact ⟨b, first.trans second, bp, rfl, keepB⟩
  rw [if_neg hf] at bp
  rw [if_neg hf, if_neg hf]
  have third := top c tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs, tipTest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.1, span.load 16 (by decide) (by decide)⟩)
  exact ⟨_, (first.trans second).trans third, branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl, keepB.trans (kept rfl rfl)⟩


theorem seek (site : CodeAt im base (words .ht0) ∧ base = 0x3954 ∨
    base ≠ 0x3954 ∧ Window im base ∧ CodeAt im (loc base 1) (LowerSeek.slice 1 3)) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (seekCost s) (seekCost s) t ∧ t.pc = loc base (LowerSeek.seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  rcases site with ⟨ht0,rfl⟩ | ⟨ne,shared,mid⟩
  · exact topSeek ht0 pc span
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := shared.segment rootTest rfl (by decide) (by intro l; cases l <;> rfl)
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,LowerSeek.seekPC,hr,if_true] at ap ⊢
    exact ⟨a,start,ap,rfl,ka⟩
  simp only [seekCost,LowerSeek.seekPC,if_neg hr,fullIndex,if_neg ne] at ap ⊢
  let b := out base 1 LowerSeek.room.res a
  have test : Steps im a 3 3 b := symRun_reloc LowerSeek.room rfl mid a ap (by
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
  have last := shared.segment tipTest rfl (by decide) (by intro l; cases l <;> rfl) bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(start.trans test).trans last,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩


theorem visit (l : Layer) (pc : s.pc = LowerFrames.seekPC l) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps (block l) s (seekCost s) (seekCost s) t ∧
      t.pc = loc (LowerFrames.seekPC l) (LowerSeek.seekPC (LowerFrames.seekPC l) s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  refine Alias29.U2752.LogHeap.Seek.seek ?_ pc span
  cases l
  · exact .inr ⟨by decide,shared .ht2,CodeAt.sub (placed .ht2) 1 3 (by decide)⟩
  · exact .inr ⟨by decide,shared .ht1,CodeAt.sub (placed .ht1) 1 3 (by decide)⟩
  · exact .inl ⟨placed .ht0,rfl⟩

end Alias29.U2752.LogHeap.Seek
