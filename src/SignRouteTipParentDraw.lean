import SignRouteTipParentHash

/-! Return from the first matched parent. Its own parent has STEP zero,
so the empty partner range leads directly back to seek. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}
open TopSeek (Span word_eq_getWord32)

def grand (l : Layer) := addr ((cut l / 2) / 2)
def parentSlot (l : Layer) := lists l (cut l / 2)

private theorem mono {i j : Nat} (lo : i ≤ j) (hi : j ≤ LowerFrames.count l) :
    (lists l i).toNat ≤ (lists l j).toNat := by
  induction j, lo using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    rw [LowerFrames.list_step hi]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem parent_span (l : Layer) :
    0xc0000 ≤ (parentSlot l).toNat ∧ (parentSlot l).toNat + 32 ≤ (headSlot l).toNat ∧
      (parentSlot l).toNat % 8 = 0 := by
  have hi : cut l / 2 < LowerFrames.count l := by cases l <;> decide
  obtain ⟨lo,_,align⟩ := LowerFrames.list_span hi.le
  refine ⟨lo,?_,align⟩
  have bound := mono (l := l) (i := cut l / 2 + 1) (j := cut l)
    (by cases l <;> decide) (by cases l <;> decide)
  have := LowerFrames.cap_pos (by cases l <;> decide) hi
  rw [LowerFrames.list_step hi] at bound
  unfold parentSlot headSlot
  omega

structure Returned (h : Hash) (l : Layer) (r u m w f : MachineState) : Prop where
  inserted : ParentStored h l r u m w
  pc : f.pc = seekPC l
  draw : TopSeek.AfterZero (grand l) w f

theorem PairEntry.draw (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y)
    (out : ParentStored h l r u m w) : ∃ f, Steps image w 21 21 f ∧ Returned h l r u m w f := by
  obtain ⟨lo,_,align⟩ := parent_span l
  have pc : w.pc = loc (seekPC l) 18 := by
    rw [out.pc,OwnerMatched.destination,a.ordered.mode,if_pos rfl]
  have ptr := (out.regs .x4 (by decide)).trans a.ordered.frame
  have mode := (out.regs .x7 (by decide)).trans a.ordered.mode
  have keep (q : Word) (loq : 0x92000 ≤ q.toNat) (hiq : q.toNat < 0xc0000)
      (ne : q ≠ parentPtr l) : w.getMem q = m.getMem q :=
    out.mem q (.inr (by omega)) (by rw [a.ordered.frame]; exact ne)
      (.inl (by rw [(a.empty d).dest]; exact lt_of_lt_of_le hiq lo)) (fun _ h => by omega)
  have parent : field w 20 = grand l := by
    rw [field,ptr,word,show alignToDword (BitVec.ofNat 64 20) = 16 from rfl,
      keep _ (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)]
    have p := (a.empty d).parent
    rw [TopHash.parent,a.ordered.frame] at p
    exact p
  have step : word w (grand l) 24 = 0 := by
    have orig := d.init.ready.read ((cut l / 2) / 2) (by cases l <;> decide) (by cases l <;> decide)
    have old : word w (grand l) 24 = word s (grand l) 24 := by
      rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
        keep _ (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide),
        a.heap d _ (by cases l <;> decide) (by cases l <;> decide)
          (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)]
    rw [old,word_eq_getWord32 (by cases l <;> decide)]
    exact (congrArg (BitVec.zeroExtend 64) orig.step).trans rfl
  have start : word w (w.getReg .x4) 0 = parentSlot l := by
    rw [word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact out.startEq.trans (a.empty d).start
  have span : Span (word w (w.getReg .x4) 0) 32 := by
    rw [start]
    exact ⟨align,(parent_span l).2.1.trans ((head_span l).2.1.trans (by decide))⟩
  obtain ⟨f,path,next,draw⟩ := (LowerFrames.site l).shared.zero_draw pc mode parent step
    (by rw [ptr]; unfold Span; cases l <;> decide)
    (by unfold Span; cases l <;> decide)
    (by rw [ptr]; unfold Span; cases l <;> decide) span
  exact ⟨f,path,out,next,draw⟩

theorem PairEntry.returned (a : PairEntry h l u y x m) (d : TwoTips h l r u s t z v y) :
    ∃ w f, LowerLeaf.Exact h m f 68 215 1 ∧ Returned h l r u m w f := by
  obtain ⟨w,run,out⟩ := a.parent d
  obtain ⟨f,step,next⟩ := a.draw d out
  exact ⟨w,f,run.trans (.steps step),next⟩

#print axioms parent_span
#print axioms PairEntry.draw
#print axioms PairEntry.returned
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
