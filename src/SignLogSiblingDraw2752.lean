import SignLogTipDraw2752

/-! See docs/reduction/SignLogTipDraw2752.md. -/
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

open TopSeek (word)
open Tip (Second Landed secondLimb secondWords secondHeader firstAnswer)
variable {l : Layer} {s t u v z : MachineState} {h : Hash} {a : BitVec 256}

private theorem fixed_low (next : Second l z v)
    (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) a t z)
    (x : Word) (hx : x.toNat < 0x92000) :
    v.getMem x = t.getMem x := by
  have lo := (head_span l).1
  refine (next.mem _ ?_).trans (saved.mem _ ?_ (.inl (by omega)))
  all_goals rintro rfl; cases l <;> exact absurd hx (by decide)

theorem sibling_ready (next : Second l z v) (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z)
    (out : Landed h l u s t) : TopHash.TipReady v := by
  have reg (j : Reg) (x : j ∉ TopSeek.scratch) (y : j ∉ [.x8,.x9,.x16,.x19]) :=
    (next.regs j x).trans (saved.regs j y)
  refine ⟨⟨(reg _ (by decide) (by decide)).trans out.parsed.mode,
    (reg _ (by decide) (by decide)).trans out.parsed.src,
    (reg _ (by decide) (by decide)).trans out.parsed.len,
    (reg _ (by decide) (by decide)).trans out.parsed.dst,
    (reg _ (by decide) (by decide)).trans out.parsed.radix⟩,?_,?_⟩
  · rw [next.node]
    constructor <;> cases l <;> decide
  · rw [next.triple_ptr]
    constructor <;> decide

theorem sibling_index (next : Second l z v) (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z)
    (out : Landed h l u s t) : v.getMem 0x2008 = u.getMem 0xb2008 :=
  (fixed_low next saved _ (by decide)).trans out.index

theorem sibling_limb (next : Second l z v) (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : LogHeap.First l u s) (j : Nat) (hj : j < 9) :
    secondLimb v j = secondLimb u j := by
  let x := 0x80048 + w (8*j)
  have b : 0x80000 ≤ x.toNat ∧ x.toNat < 0x92000 := by
    unfold x
    interval_cases j <;> decide
  refine (fixed_low next saved x b.2).trans ((out.mem _ (.inr (by omega))).trans
    (init.mem _ ?_ ?_ (.inl (by unfold LowerFrames.base; omega))))
  all_goals generalize x = q at *; rintro rfl; exact absurd b (by decide)

theorem sibling_words (next : Second l z v) (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : LogHeap.First l u s) :
    TopHash.tipWords v = secondWords l (u.getMem 0xb2008) (secondLimb u) := by
  have eq := sibling_limb next saved out init
  funext j
  match j with
  | 0 =>
    change TopHash.tipHeader v = secondHeader l _
    rw [TopHash.tipHeader,TopHash.header,next.node,next.tag,next.nonce,
      show (0 : Word) <<< (33 : Nat) = 0#64 by rfl,BitVec.or_zero,next.triple_ptr,
      secondHeader,←eq 2 (by decide),←eq 5 (by decide),←eq 8 (by decide)]
    rfl
  | 1 => exact sibling_index next saved out
  | 2 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 0 (by decide)
  | 3 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 1 (by decide)
  | 4 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 3 (by decide)
  | 5 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 4 (by decide)
  | 6 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 6 (by decide)
  | 7 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 7 (by decide)
  | _+8 => rfl

theorem sibling_draw (next : Second l z v)
    (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : LogHeap.First l u s) :
    ∃ y, Prefix image h (stop l) v y (Tip.drawSteps l) ∧
      TracePrefix h (stop l) v y (Tip.drawSteps l) (drawCalls l h v) ∧
      Tip.Sibling h l u v y ∧ LowerFrame v y := by
  obtain ⟨y,path,trace,⟨parsed,nonce,frame⟩,full⟩ := draw h next.pc (sibling_ready next saved out)
  have words := sibling_words next saved out init
  have tag : TopHash.tipHeader v = secondHeader l (secondLimb u) := congrFun words 0
  have index := sibling_index next saved out
  rw [Tip.Draw.answer,tag,index,words] at parsed
  have mode := (next.regs .x7 (by decide)).trans ((saved.regs _ (by decide)).trans out.batch)
  refine ⟨y,path,trace,⟨parsed,nonce.trans next.nonce,(frame.regs _ (by decide)).trans next.node,
    (frame.regs _ (by decide)).trans mode,frame.tree.trans index,?_,?_,frame⟩,full⟩
  · rw [word,frame.mem _ (by cases l <;> decide)]
    exact next.step
  · rw [word,frame.mem _ (by cases l <;> decide)]
    exact next.cursor

end Alias29.U2752.SignerLog.Scan.PathWindow
