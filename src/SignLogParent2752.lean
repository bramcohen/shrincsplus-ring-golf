import SignLogNonroot2752

/-! See docs/reduction/SignLogNonroot2752.md. -/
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

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
open Tip (parentPtr siblingPtr)
open HT3.Matched (Table)
variable {l : Layer} {s t u v z y x m : MachineState} {h : Hash}

theorem MatchedPair.mem (a : MatchedPair h l u s t z v y x m) (q : Word)
    (par : q ≠ parentPtr l + 24) (node : q ≠ siblingPtr l)
    (gap : q.toNat < (rightSlot l).toNat ∨ (rightSlot l).toNat + 32 ≤ q.toNat) :
    m.getMem q = y.getMem q := (a.ordered.keep q par).trans (a.inserted.mem q node gap)

theorem MatchedPair.ready (a : MatchedPair h l u s t z v y x m) :
    TopHash.PairReady m := by
  have reg (j : Reg) (hs : j ∉ TopSeek.scratch) (hk : j ∉ [.x8,.x9,.x16,.x19]) :=
    (a.ordered.regs j hs).trans (a.inserted.regs j hk)
  have root : m.getReg .x6 = 0x92040 :=
    (reg _ (by decide) (by decide)).trans ((a.sibling.frame.regs _ (by decide)).trans
      ((a.next.regs _ (by decide)).trans ((a.saved.regs _ (by decide)).trans a.first.root)))
  refine ⟨⟨(reg _ (by decide) (by decide)).trans a.sibling.parsed.mode,
    (reg _ (by decide) (by decide)).trans a.sibling.parsed.src,
    (reg _ (by decide) (by decide)).trans a.sibling.parsed.len,
    (reg _ (by decide) (by decide)).trans a.sibling.parsed.dst,
    (reg _ (by decide) (by decide)).trans a.sibling.parsed.radix⟩,?_,?_,?_,?_⟩
  · rw [a.ordered.frame,root]; cases l <;> decide
  · rw [a.ordered.frame]; constructor <;> cases l <;> decide
  · obtain ⟨lo,hi,align⟩ := head_span l
    rw [a.ordered.left]
    exact ⟨by omega,le_trans (Nat.add_le_add_right hi 16) (by decide),align⟩
  · obtain ⟨lo,hi,align⟩ := right_span l
    rw [a.ordered.right]
    exact ⟨by omega,by unfold MEMORY_BYTES; omega,align⟩

def parentMod (l : Layer) : Nat := LowerFrames.choose l 16 1 8

theorem MatchedPair.heap_at (a : MatchedPair h l u s t z v y x m)
    (q : Word) (lo : 0x92000 ≤ q.toNat) (hi : q.toNat < 0xc0000)
    (left : q ≠ addr (LowerFrames.cut l)) (right : q ≠ siblingPtr l) (par : q ≠ parentPtr l + 24) :
    m.getMem q = s.getMem q :=
  (a.mem q par right (.inl (lt_of_lt_of_le hi (right_span l).1))).trans
    (a.toDrawnPair.heap q lo hi left par)

theorem MatchedPair.empty (a : MatchedPair h l u s t z v y x m) :
    EmptyFrame l (LowerFrames.cut l / 2) m := by
  apply emptyFrame a.init (by cases l <;> decide) (by cases l <;> decide)
    a.ordered.frame (by cases l <;> rfl)
  rintro _ (rfl|rfl|rfl) <;> apply a.heap_at <;> cases l <;> decide

/-- The matched parent has an empty list. Its own parent supplies the
modulus used to label the next insertion. -/
theorem MatchedPair.table (a : MatchedPair h l u s t z v y x m) :
    Table m 0 (parentMod l) := by
  have empty := a.empty
  have eq := empty.start.trans empty.dest.symm
  refine ⟨empty.space,by rw [eq]; exact empty.space.nodeBefore,
    by rw [eq]; exact empty.space.dest.align,by rw [eq]; rfl,?_,empty.modulus.trans ?_⟩
  · unfold Uniform2752.JoinLabel.Fits
    cases l <;> decide
  · cases l <;> rfl

theorem MatchedPair.parent (a : MatchedPair h l u s t z v y x m) :
    ∃ w k, Prefix image h (stop l) m w k ∧ TracePrefix h (stop l) m w k [request m] ∧
      k ≤ 51 ∧ OwnerMatched.Inserted (seekPC l) (matched l) m w (h (request m)) 0 (parentMod l) ∧
      w.pc = loc (seekPC l) 18 ∧ LowerFrame m w := by
  obtain ⟨w,k,run,calls,cap,out⟩ := nonroot h a.pc a.ready a.table
  refine ⟨w,k,run,calls,cap,out,?_,inserted_frame a.table out ?_ ?_⟩
  · rw [out.pc,OwnerMatched.destination,a.ordered.mode,if_pos rfl]
  · rw [a.ordered.frame]
    cases l <;> decide
  · rw [a.empty.dest]
    have hi := (LogHeap.list_span (l := l) (j := LowerFrames.cut l/2) (by cases l <;> decide)).2.1
    omega

end Alias29.U2752.SignerLog.Scan.PathWindow
