import SignLogSeekRow2752

/-! See docs/reduction/SignLogSeekRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc Span Kept Write Range stateAddr incWord current clipped slot rowPC rowCost)
variable {l : Layer} {s t u v : MachineState} {n k c : Nat} {h : Hash} {a : Word}

open TopSeek (word field word_eq_getWord32)
open Tip (parentPtr)
variable {z y x m r : MachineState}

def grand (l : Layer) := addr ((LowerFrames.cut l / 2) / 2)

theorem MatchedPair.grand_seek (a : MatchedPair h l u s t z v y x m)
    (out : OwnerMatched.Inserted (seekPC l) (Tip.matched l) m r
      (h (OwnerMatched.request m)) 0 (parentMod l)) :
    ∃ f, Prefix image h (stop l) r f 21 ∧ TracePrefix h (stop l) r f 21 [] ∧
      f.pc = seekPC l ∧ TopSeek.AfterZero (grand l) r f ∧ LowerFrame r f := by
  obtain ⟨lo,hi,align⟩ := LogHeap.list_span (l := l) (j := LowerFrames.cut l / 2)
    (by cases l <;> decide)
  have pc : r.pc = loc (seekPC l) 18 := by
    rw [out.pc,OwnerMatched.destination,a.ordered.mode,if_pos rfl]
  have ptr := (out.regs .x4 (by decide)).trans a.ordered.frame
  have mode := (out.regs .x7 (by decide)).trans a.ordered.mode
  have keep (q : Word) (loq : 0x92000 ≤ q.toNat) (hiq : q.toNat < 0xc0000)
      (ne : q ≠ parentPtr l) : r.getMem q = m.getMem q :=
    out.mem q (.inr (by omega)) (by rw [a.ordered.frame]; exact ne)
      (.inl (by rw [a.empty.dest]; exact lt_of_lt_of_le hiq lo)) (fun _ h => by omega)
  have parent : field r 20 = grand l := by
    rw [field,ptr,word,show alignToDword (BitVec.ofNat 64 20) = 16 from rfl,
      keep _ (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)]
    have p := a.empty.parent
    rw [TopHash.parent,a.ordered.frame] at p
    exact p
  have step : word r (grand l) 24 = 0 := by
    have orig := a.init.toReady.read ((LowerFrames.cut l / 2) / 2) (by cases l <;> decide) (by cases l <;> decide)
    have old : word r (grand l) 24 = word s (grand l) 24 := by
      rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
        keep _ (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide),
        a.heap_at _ (by cases l <;> decide) (by cases l <;> decide)
          (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)]
    rw [old,word_eq_getWord32 (by cases l <;> decide)]
    exact (congrArg (BitVec.zeroExtend 64) orig.step).trans rfl
  have start : word r (r.getReg .x4) 0 = LogHeap.lists l (LowerFrames.cut l / 2) := by
    rw [word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact out.startEq.trans a.empty.start
  have span : Span (word r (r.getReg .x4) 0) 32 := by
    rw [start]
    exact ⟨align,le_trans (Nat.add_le_add_right hi 32) (by decide)⟩
  obtain ⟨f,path,next,draw⟩ := (LogHeap.Seek.shared l).zero_draw pc mode parent step
    (by rw [ptr]; unfold Span; cases l <;> decide)
    (by unfold Span; cases l <;> decide)
    (by rw [ptr]; unfold Span; cases l <;> decide) span
  obtain ⟨p,q⟩ := seek_trace h path
  refine ⟨f,p,q,next,draw,LowerFrame.of_full ?_⟩
  intro b hb
  have band := (away hb).2
  apply draw.keep
  rintro rfl
  cases l <;> exact absurd band (by decide)

end Alias29.U2752.SignerLog.Scan.PathWindow
