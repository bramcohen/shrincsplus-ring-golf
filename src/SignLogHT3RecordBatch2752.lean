import SignLogHT3RecordMove2752
import HT3LoopOutside2752

/-! See docs/reduction/SignLogHT3RecordBatch2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

structure Band (j : Nat) (g : Loop.Layout) : Prop where
  lo : 2 ≤ j
  hi : j ≤ 5
  frame : g.f = atFrame j
  kid : g.kids = atFrame (2*j)
  base : lower j ≤ g.a
  stop : g.d+4*g.cap ≤ upper j
  left : lower (2*j) ≤ g.l
  right : lower (2*j+1) ≤ g.q

variable {s t entry : MachineState} {j p m : Nat} {g : Loop.Layout}
  {im : Image} {b : Word} {ys : Items} {c : ExecCost}

theorem batch_move (v : Band j g) (h : Loop.Input g p m s)
    (a : Loop.Batch im b g p m s t ys c) : Move s t j := by
  have lo := v.lo
  have hi := v.hi
  have fr := v.frame
  have base := v.base
  have top := v.stop
  have lowerBound := (limits j).1
  have upperBound : upper j ≤ 0x1ef860 := by unfold upper lower; split_ifs <;> omega
  have space := h.space
  have count := a.blocks
  have hdr (i d : Nat) (low : 2 ≤ i) (lim : i < 824)
      (off : d < 64) (al : d%4=0)
      (diff : i ≠ j ∨ (d ≠ 4 ∧ d ≠ 44 ∧ d ≠ 52)) :
      read t (atFrame i+d) = read s (atFrame i+d) := by
    unfold atFrame at fr ⊢
    exact a.unchanged _ ⟨by omega,by omega⟩ (.inr (by omega)) (by omega)
      (by omega) (by omega) (.inl (by omega))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,lo,hi,a.regs _ (by decide),?_,?_,?_⟩
  · intro i l r
    rw [start_read _ r,start_read _ r]
    exact hdr i 0 l r (by decide) (by decide) (.inr (by decide))
  · intro i l r ne
    rw [end_read _ r,end_read _ r]
    exact hdr i 4 l r (by decide) (by decide) (.inl ne)
  · rw [end_read _ (by omega : j < 824),end_read _ (by omega : j < 824),← fr,h.endEq,a.endEq]
    omega
  · rw [end_read _ (by omega : j < 824),← fr,a.endEq]
    omega
  · intro x ge away
    unfold atFrame at fr
    exact a.memory h.toBounds x (.inr (by omega)) (.inr (by omega)) (by omega)
  · intro x hx
    unfold Launch.CallerAddr at hx
    unfold atFrame at fr
    exact a.memory h.toBounds x (by omega) (by omega) (by omega)
  · intro i l r ne d hd
    have ok : ∀ z ∈ [24,28,44,48,52], z < 64 ∧ z%4=0 := by decide
    exact hdr i d l (by omega) (ok d hd).1 (ok d hd).2 (.inl ne)
  · intro d ge al lim
    unfold atFrame at fr
    exact a.unchanged _ ⟨al,lim⟩ (.inr (by omega)) (by omega) (by omega)
      (by omega) (.inr (by omega))

theorem Live.batch (v : Live entry s j) (band : Band j g)
    (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Loop.Input g p m s) (a : Loop.Batch im b g p m s t ys c) :
    Live entry t (j-1) := by
  have lo := band.lo
  have hi := band.hi
  have f := band.frame
  have kid := band.kid
  have k1 : atFrame (2*j+1)+48 = g.kids+112 := by unfold atFrame at kid ⊢; omega
  have k2 : atFrame (2*j+1)+52 = g.kids+116 := by unfold atFrame at kid ⊢; omega
  have l : ArrayIn s (2*j) g.l g.m := v.array _ (by omega) (by omega) _ _
    (by rw [← kid]; exact h.leftStart) (by rw [← kid]; exact h.leftEnd)
    band.left g.left.1 g.left.2.2
  have r : ArrayIn s (2*j+1) g.q g.n := v.array _ (by omega) (by omega) _ _
    (by rw [k1]; exact h.rightStart) (by rw [k2]; exact h.rightEnd) band.right g.right.1 g.right.2.2
  have move := batch_move band h a
  have same : listStart s j = g.a := by rw [start_read _ (by omega : j < 824),← f,h.start]
  have old : listEnd s j = g.a+32*g.r := by rw [end_read _ (by omega : j < 824),← f,h.endEq]
  have first := (move.start _ lo (by omega)).trans same
  have last : listEnd t j = g.a+32*(g.r+c.blocks) := by
    rw [end_read _ (by omega : j < 824),← f,a.endEq]
  have path := a.linked code pc h
  refine move.finish v (batch_links path same old first last (v.links j lo (by omega))
    l r (fun b hb => move.toGrowth.extend (by omega) (by omega))) ?_ ?_
  · intro d n hd eq _ _ _
    rw [← f,a.used] at eq
    have out : read t (atFrame j+48) = g.d := by
      have base := (limits j).1.trans band.base
      rw [← f]
      unfold atFrame at f
      exact (a.unchanged _ ⟨by omega,by omega⟩ (.inr (by omega)) (by omega)
        (by omega) (by omega) (.inl (by omega))).trans h.out
    have : d = g.d := hd.symm.trans out
    have size : n = (survivors ys).length := by omega
    rw [this,size]
    exact batch_array path first last a.output
  · rw [← f,a.completeEq,last]
    omega

#print axioms batch_move
#print axioms Live.batch
end Alias29.U2752.SignerLog.HT3Walk.Bank
