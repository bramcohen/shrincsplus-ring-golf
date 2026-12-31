import SignLogTipSave2752
import SignRouteTipSibling

/-! See docs/reduction/SignLogSibling2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open LowerFrames (Header Descent count frame_span)
open TopSeek (Span Kept word_eq_getWord32)

variable {s t u : MachineState} {l : Layer} {j d : Nat} {p q x : Word}

theorem header_installed (ready : LogHeap.Ready l u s) (lo : 2 ≤ j) (hi : j < count l)
    (left : ((if j < count l / 2 then (w j <<< (7 : Nat)) + 0x92000 else 0).truncate 32).zeroExtend 64 = x)
    (same : ∀ off ∈ [4,8,16], TopSeek.word t (addr j) off = TopSeek.word s (addr j) off) :
    Header t (addr j) x := by
  have f := ready.read j (by omega) hi
  have span := frame_span hi
  have rd := word_eq_getWord32 span.1 s
  refine ⟨span,?_,?_⟩
  · rw [same 4 (by decide),same 8 (by decide),rd,rd]
    change ((s.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((s.getWord32 (addr j + 8)).zeroExtend 64) = true
    rw [f.finish,f.limit,LogHeap.room lo hi]
  · rw [same 16 (by decide),rd]
    exact (congrArg (BitVec.zeroExtend 64) f.left).trans left

private theorem header_visit (pc : t.pc = seekPC l) (ptr : t.getReg .x4 = p)
    (nr : p ≠ t.getReg .x6) (f : Header t p x) :
    ∃ y, Steps (LogHeap.Seek.block l) t 6 6 y ∧ y.pc = TopSeek.loc (seekPC l) (if x = 0 then 65 else 6) ∧
      y.getReg .x4 = p ∧ Kept t y := by
  have root : TopSeek.root t = false := by
    rw [TopSeek.root,ptr]; exact beq_eq_false_iff_ne.mpr nr
  have free : TopSeek.full t = false := by
    rw [TopSeek.full,TopSeek.field,TopSeek.field,ptr,f.free]; rfl
  have tip : TopSeek.tip t = (x == 0) := by rw [TopSeek.tip,TopSeek.field,ptr,f.left]
  obtain ⟨y,path,here,pos,keep⟩ := LogHeap.Seek.visit l pc (ptr.symm ▸ f.span)
  simp only [LowerSeek.seekPC,TopSeek.seekCost,root,free,tip,Bool.false_eq_true,if_false,
    beq_iff_eq] at path here
  exact ⟨y,path,here,pos.trans ptr,keep⟩

theorem header_descend (f : Header s p x) (pc : s.pc = seekPC l)
    (ptr : s.getReg .x4 = p) (mode : s.getReg .x7 = 0)
    (nr : p ≠ s.getReg .x6) (child : x ≠ 0) (cursor : TopSeek.word s p 28 = 0) :
    ∃ y, Steps (LogHeap.Seek.block l) s 18 18 y ∧ y.pc = seekPC l ∧
      y.getReg .x4 = x + TopSeek.offset (TopSeek.word s p 24) ∧ Kept s y := by
  obtain ⟨v,go,here,pos,keep⟩ := header_visit pc ptr nr f
  rw [if_neg child] at here
  obtain ⟨y,path,resume,done⟩ := (LogHeap.Seek.shared l).join here (by rw [pos]; exact f.span)
  have same (k : Nat) : TopSeek.field v k = TopSeek.word s p k := by
    rw [TopSeek.field,pos,TopSeek.word,TopSeek.word,MachineState.getMem,MachineState.getMem,keep.mem]
  have empty : TopSeek.live v = false := by rw [TopSeek.live,same,cursor]; rfl
  have idle : TopSeek.batch v = false := by rw [TopSeek.batch,keep.regs _ (by decide),mode]; rfl
  have frame := done.frame
  simp only [TopSeek.joinCost,TopSeek.joinPC,empty,idle,Bool.false_eq_true,
    Bool.false_or,if_false] at path resume frame
  rw [TopSeek.draw,same,same,f.left] at frame
  rw [TopSeek.loc,Nat.mul_zero,BitVec.add_zero] at resume
  exact ⟨y,go.trans path,resume,frame,keep.trans done.toKept⟩

private theorem read (keep : Kept s t) (p : Word) (off : Nat) :
    TopSeek.word t p off = TopSeek.word s p off := by
  rw [TopSeek.word,TopSeek.word,MachineState.getMem,MachineState.getMem,keep.mem]

private theorem header_move (test : Header s p x) (keep : Kept s t) : Header t p x :=
  ⟨test.span,by rw [read keep,read keep]; exact test.free,by rw [read keep]; exact test.left⟩

private theorem descent_follow (path : Descent s p d q) (pc : t.pc = seekPC l)
    (ptr : t.getReg .x4 = p) (idle : t.getReg .x7 = 0) (keep : Kept s t) :
    ∃ v, Steps (LogHeap.Seek.block l) t (18*d + 6) (18*d + 6) v ∧ v.pc = tipPC l ∧
      v.getReg .x4 = q ∧ Kept t v := by
  induction path generalizing t with
  | tip nr test =>
    obtain ⟨v,step,next,node,same⟩ := header_visit pc ptr
      (by rw [keep.regs _ (by decide)]; exact nr) (header_move test keep)
    exact ⟨v,step,next,node,same⟩
  | @draw p x y q d nr test child cursor edge tail ih =>
    obtain ⟨v,step,next,node,same⟩ := header_descend (header_move test keep) pc ptr idle
      (by rw [keep.regs _ (by decide)]; exact nr) child
      (by rw [read keep]; exact cursor)
    rw [read keep,edge] at node
    obtain ⟨w,run,here,pos,last⟩ := ih next node ((same.regs _ (by decide)).trans idle)
      (keep.trans same)
    rw [show 18*(d+1)+6 = 18+(18*d+6) by omega]
    exact ⟨w,step.trans run,here,pos,same.trans last⟩

theorem descent_run (path : Descent s p d q) (pc : s.pc = seekPC l)
    (ptr : s.getReg .x4 = p) (idle : s.getReg .x7 = 0) :
    ∃ v, Steps (LogHeap.Seek.block l) s (18*d + 6) (18*d + 6) v ∧ v.pc = tipPC l ∧
      v.getReg .x4 = q ∧ Kept s v :=
  descent_follow path pc ptr idle ⟨.refl _ _,rfl⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
