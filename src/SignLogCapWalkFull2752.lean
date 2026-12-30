import SignLogCapWalkSeek2752
import SignLogCapWalkStore2752
import SignLogCapWalkMiss2752
import SignLogOwnerCallSites2752
import SignLogCapChildAtRow2752

/-! Full rows return immediately, even before the leaf/internal test.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout full_exit)
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog.Scan.PathWindow.OwnerPair (paidEnter)
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Height} {l : Tree} {s : MachineState} {c : Nat → Nat} {j : Nat}

theorem Store.dispatch (a : Store h s c) (lo : 2 ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (root : s.getReg .x6 = 0x101040) (base : s.getReg .x3 = 0x100000)
    (ra : s.getMem 0x100000 = l.link) :
    (∃ t, Steps image s 8 8 t ∧ Miss l s t) ∨
    (c j < (childLayout h).cap j ∧ ∃ t, Steps image s 6 6 t ∧ TopSeek.Kept s t ∧
      t.getReg .x4 = framePtr j ∧ t.pc = TopSeek.loc l.seek (if TopSeek.tip s then 65 else 6)) := by
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have no : TopSeek.root s = false := by
    rw [TopSeek.root,ptr,root]
    exact beq_eq_false_iff_ne.mpr (Lazy.frame_ne lo small)
  obtain ⟨u,run,next,node,keep⟩ := paidEnter pc (by rw [ptr]; exact Lazy.frame_span small) no
  by_cases hf : TopSeek.full s = true
  · simp only [if_pos hf] at run next
    have br := full_exit (h := Lazy.siteHeight l) (s := u)
      (by rw [next]; cases l <;> rfl)
    have atMiss : (u.setPC (Lazy.siteHeight l).miss).pc = l.pc 55 := by cases l <;> rfl
    obtain ⟨t,back,out⟩ := miss atMiss ((keep.regs _ (by decide)).trans base)
      ((congrFun keep.mem _).trans ra)
    exact .inl ⟨t,(run.trans br).trans back,out.back,out.zero,
      out.stack.trans (keep.regs .x2 (by decide)),out.mem.trans keep.mem⟩
  · simp only [if_neg hf] at run next
    refine .inr ⟨?_,u,run,keep,node.trans ptr,next⟩
    have w := a.placed.window lo hi
    by_contra bad
    apply hf
    rw [TopSeek.full,TopSeek.field,TopSeek.field,ptr,BitVec.ult,w.endEq,w.limitEq,
      decide_eq_false (by unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot; omega)]
    rfl

#print axioms Store.dispatch
end Alias29.U2752.LogCap.OwnerWalk
