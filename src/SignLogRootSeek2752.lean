import SignLowerPacket
import SignLogTransport2752

/-! Dispatch at the three lower seek PCs of the log signer. HT0 uses
the short seek. HT1 and HT2 use the longer variant, whose full exit
is sixteen instructions later. Both layouts share the root and child
dispatch steps in TopSeek. -/
namespace Alias29.U2752.SignerLog.RootSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LowerSeek (Site fullIndex slice room)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {base : Word} {s : MachineState} {i n : Nat} {r : Result}

private theorem ht0_at : CodeAt image 0x3954 TopSeek.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem either (site : Site base) :
    base = 0x3954 ∨ base ≠ 0x3954 ∧ CodeAt image base middleCode := by
  cases site
  · exact .inl rfl
  all_goals exact .inr ⟨by decide,CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

theorem shared (site : Site base) : Shared image base := by
  rcases either site with rfl | ⟨_,mid⟩
  · exact Or.inl ht0_at
  · exact Or.inr (.inr mid)

private theorem run (mid : CodeAt image base middleCode)
    (exec : symRun {} (slice i n) 0x1000 n = some r)
    (indep : allPcIndep (slice i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps image s r.steps r.cycles (out base i r s) :=
  symRun_reloc exec indep (CodeAt.sub mid i n bound) s pc valid

theorem seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (LowerSeek.seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  rcases either site with rfl | ⟨ne,mid⟩
  · exact TopSeek.seek ht0_at pc span
  let a := out base 0 rootTest.res s
  have start : Steps image s 1 1 a := (shared site).segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,LowerSeek.seekPC,hr,if_true] at ap ⊢
    exact ⟨a,start,ap,rfl,ka⟩
  simp only [seekCost,LowerSeek.seekPC,if_neg hr,fullIndex,if_neg ne] at ap ⊢
  let b := out base 1 room.res a
  have test : Steps image a 3 3 b := run mid room rfl (by decide) ap (by
    simp only [Result.obligs,room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 175 else 4) :=
    branch 0x12b8 0x100c (by
      simp only [room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,start.trans test,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have last := (shared site).segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(start.trans test).trans last,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩

#print axioms shared
#print axioms seek
end Alias29.U2752.SignerLog.RootSeek
