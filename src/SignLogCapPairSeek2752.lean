import SignLogCapPairCompare2752
import SignLogStoreSite2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopSeek
variable {l : Tree} {s t u : MachineState} {n : Nat}

open OwnerSeek (room)

def seekBlocks (l : Tree) : Walk.Blocks :=
  [(l.seek,ownerCode.take 27),(loc l.seek 55,(ownerCode.drop 55).take 2)]

theorem seekOld (l : Tree) : Walk.Placed Signer.image (seekBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seekNew (l : Tree) : Walk.Placed image (seekBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem enter (pc : s.pc = l.seek) (span : Span (s.getReg .x4) 64)
    (hr : root s = false) (hf : full s = false) :
    ∃ t, Quiet image ownerStop s t 6 ∧ t.pc = loc l.seek (if tip s then 65 else 6) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let site := seekSite l
  let a := out l.seek 0 rootTest.res s
  have first : Steps Signer.image s 1 1 a := site.shared.segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc l.seek (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  rw [if_neg (by simp [hr])] at ap
  let b := out l.seek 1 room.res a
  have second : Steps Signer.image a 3 3 b := symRun_reloc room rfl (CodeAt.sub site.code 1 3 (by decide)) a ap (by
    simp only [Result.obligs,room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc l.seek (if full s then 150 else 4) :=
    branch 0x1254 0x100c (by
      simp only [room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  rw [if_neg (by simp [hf])] at bp
  have third := site.shared.segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  have test : OwnerWalk.test (seekBlocks l) 4 s.pc := by rw [pc]; cases l <;> decide +kernel
  have check : OwnerWalk.test (seekBlocks l) 2 b.pc := by rw [bp]; cases l <;> decide +kernel
  have pre := (OwnerWalk.transfer (seekOld l) (seekNew l) test (first.trans second) le_rfl).2
  have post := (OwnerWalk.transfer (seekOld l) (seekNew l) check third le_rfl).2
  exact ⟨_,LogHeads.StoreSite.Quiet.join pre post,
    branch 0x10f4 0x1008 rfl (by decide) (by decide),rfl,kb.trans (kept rfl rfl)⟩

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
