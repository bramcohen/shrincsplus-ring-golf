import SignLogHT3RecordBank2752
import HT3RootSigner2752

/-! See docs/reduction/SignLogHT3RecordRoot2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
open TopBatch (prepared)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {entry s t : MachineState} {m n i j : Nat} {g : Loop.Layout}
  {im : Image} {b ra : Word} {ys : Items} {c : ExecCost}

theorem Live.root (v : Live entry t 1) (x4 : t.getReg .x4 = 0x92040)
    (kids : read t 0x92050 = 0x92080)
    (l : read t 0x920b0 = 0x1303c0) (le : read t 0x920b4 = 0x1303c0+4*m)
    (r : read t 0x920f0 = 0x1ae7f8) (re : read t 0x920f4 = 0x1ae7f8+4*n)
    (lm : m ≤ 7183) (rn : n ≤ 7183)
    (first : TopCombine.First (prepared t) m n i j) : Root.Readable t i j := by
  have child : TopCombine.child t = 0x92080 := by
    rw [TopCombine.child,x4]
    exact (TopBatch.word_read t 0x92050).trans (congrArg TopBatch.w kids)
  have x28 : (prepared t).getReg .x28 = 0x92080 := child
  have x29 : (prepared t).getReg .x29 = w 0x1303c0 := by
    change TopCombine.read t (TopCombine.child t + 48) = _
    rw [child]
    exact (TopBatch.word_read t 0x920b0).trans (congrArg TopBatch.w l)
  have rs : TopCombine.rightStart (prepared t) = w 0x1ae7f8 := by
    rw [TopCombine.rightStart,x28]
    exact (TopBatch.word_read t 0x920f0).trans (congrArg TopBatch.w r)
  have left := v.array 2 (by decide) (by decide) 0x1303c0 m l le
    (by decide) (by decide) (by omega) i first.left
  have right := v.array 3 (by decide) (by decide) 0x1ae7f8 n r re
    (by decide) (by decide) (by omega) j first.right
  refine readable (s := Root.chosen t i j) (Lists.congr rfl v.lists) (Records.congr rfl v.links) ?_ ?_
  · change InList _ 2 (Root.left t i)
    rw [Root.left,TopCombine.lp,x29,Last.pointer]
    exact left
  · change InList _ 3 (Root.right t j)
    rw [Root.right,TopCombine.rp,rs,Last.pointer]
    exact right

theorem Live.picked (v : Live entry t 1)
    (input : Loop.Input g 0x92040 m s) (ctx : Last.Context s g ra 0x1ae7f8 n)
    (out : Loop.Batch im b g 0x92040 m s t ys c)
    (d : g.d = 0x1303c0) (cap : g.cap = 7183) (rn : n ≤ 7183)
    (first : TopCombine.First (prepared t) (survivors ys).length n i j) :
    Root.Readable t i j := by
  have lo := ctx.heap
  have addr := ctx.last
  have x4 := out.cursor
  rw [addr] at x4
  have used := out.used
  rw [addr,d] at used
  have count := (TopBatch.survivors_length ys).trans out.size
  refine v.root x4 ?_ ?_ used ?_ ?_ (count.trans cap.le) rn first
  · exact (out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.left
  · have left := input.out
    rw [addr,d] at left
    exact (out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans left
  · exact (out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.out
  · exact (out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.used

#print axioms Live.root
#print axioms Live.picked
end Alias29.U2752.SignerLog.HT3Walk.Bank
