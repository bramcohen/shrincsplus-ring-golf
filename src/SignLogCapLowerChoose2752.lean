import SignLogCapLowerPartners2752

/-! Adapted from SignLowerSeek.Site.matched and TopSeek.matched.
See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.TopSeek.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open LogHeap.Seek (Window words installed)
open LogHeads (scanPC scanning scan_call)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s : MachineState} {l : Layer}

theorem window (l : Layer) : Window SignerLog.image (LowerFrames.seekPC l) := ⟨l,installed l⟩

def matchAt (l : Layer) := LowerSeek.matchedIndex (LowerFrames.seekPC l)

theorem choose (l : Layer) : Matched SignerLog.image (LowerFrames.seekPC l) (matchAt l) := by
  intro s pc valid
  let a := out (LowerFrames.seekPC l) 43 putCursor.res s
  have saved : Steps SignerLog.image s 2 2 a :=
    (window l).segment putCursor rfl (by decide) (by intro z; cases z <;> rfl) pc (by
      simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc (LowerFrames.seekPC l) (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have update : Write s a (savedWord s) := by
    have mem (p : Word) : a.getMem p =
        if p = stateAddr s then savedWord s else s.getMem p := rfl
    exact ⟨SymState.regsPreserved (st := putCursor.res.st) (by decide) s _,rfl,
      (mem _).trans (if_pos rfl),fun p h => (mem p).trans (if_neg h)⟩
  have carry (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) :=
    ⟨update.regs.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (congrFun k.mem _).trans update.stored,fun p h => (congrFun k.mem p).trans (update.keep p h)⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    cases l with
    | ht0 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht0) 48) (part 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc rightDraw rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x10cc) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
    | ht1 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht1) 48) (LowerSeek.slice 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.right rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
    | ht2 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht2) 48) (LowerSeek.slice 48 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.right rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
        carry _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    cases l with
    | ht0 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht0) 45) (part 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc leftDraw rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x10d8) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩
    | ht1 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht1) 45) (LowerSeek.slice 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.left rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩
    | ht2 =>
      have code : CodeAt SignerLog.image (loc (LowerFrames.seekPC .ht2) 45) (LowerSeek.slice 45 3) :=
        CodeAt.of_take (by decide) (by decide) (by decide) rfl
      have choice := symRun_reloc LowerSeek.left rfl code a ap trivial
      exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
        carry _ (kept rfl rfl) rfl,rfl,minus⟩

theorem load_tag (pc : s.pc = loc (LowerFrames.seekPC l) 38)
    (valid : Span (s.getReg .x20) 32) (deep : s.getReg .x4 ≠ s.getReg .x6) :
    ∃ t, Steps SignerLog.image s 4 4 t ∧ t.pc = loc (LowerFrames.seekPC l) 39 ∧
      t.mem = s.mem ∧ RegsPreserved [.x1,.x21] s t ∧
      t.getReg .x21 = label s (s.getReg .x20) := by
  have start : s.pc = scanPC l := pc.trans (by cases l <;> rfl)
  have last := LogHeads.Scan.deeper LogHeads.Scan.scanSite (s := scanning l s)
    rfl (valid.load 24 (by decide) (by decide)) deep
  refine ⟨_,(scan_call start).trans last,?_,rfl,?_,?_⟩
  · change ((scanPC l + 4) &&& ~~~1#64) = loc (LowerFrames.seekPC l) 39
    cases l <;> decide
  · intro z hz
    cases z <;> first | exact absurd hz (by decide) | rfl
  · rw [label,word_eq_getWord32 valid.1]
    rfl

#print axioms choose
#print axioms load_tag
end Alias29.U2752.TopSeek.Deep
