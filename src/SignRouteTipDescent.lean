import SignLowerFreshTip
import SignRouteTipParent

/-! The right-hand subtree after the first parent return. Its leftmost
tip has two new draws from the resumed seek. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word Kept)
open LowerFrames (Header Descent FreshTip tipPC)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f g : MachineState} {h : Hash}

def uncle (l : Layer) := addr (cut l / 2 + 1)
def thirdPtr (l : Layer) := addr (cut l + 2)

private theorem Returned.frameWord (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (p : Word)
    (pick : p = grand l ∨ p = uncle l ∨ p = thirdPtr l) (off : Word) (ho : off ∈ [0,8,16,32,40]) :
    f.getMem (p + off) = s.getMem (p + off) := by
  let q := p + off
  have facts : 0x92000 ≤ q.toNat ∧ q.toNat < 0xc0000 ∧ q ≠ addr (cut l) ∧
      q ≠ siblingPtr l ∧ q ≠ parentPtr l + 24 ∧ q ≠ parentPtr l ∧ q ≠ grand l + 24 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases pick with rfl|rfl|rfl <;> rcases ho with rfl|rfl|rfl|rfl|rfl <;> cases l <;> decide
  obtain ⟨lo,hi,left,right,cur,par,gp⟩ := facts
  exact out.heap a d q lo hi left right cur par gp

private theorem Returned.same (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (p : Word)
    (pick : p = grand l ∨ p = uncle l ∨ p = thirdPtr l) (off : Nat) (ho : off ∈ [4,8,16]) :
    word f p off = word s p off := by
  rw [word,word,out.frameWord a d p pick]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;> decide

theorem Returned.path (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : Descent f (grand l) 2 (thirdPtr l) := by
  have root := (out.controls a d).2.1
  have upper : Header f (grand l) (parentPtr l) :=
    Header.installed d.init.ready (j := (cut l / 2) / 2) (by cases l <;> decide)
      (by cases l <;> decide) (by cases l <;> rfl) (out.same a d _ (.inl rfl))
  have lower : Header f (uncle l) (thirdPtr l) :=
    Header.installed d.init.ready (j := cut l / 2 + 1) (by cases l <;> decide)
      (by cases l <;> decide) (by cases l <;> rfl) (out.same a d _ (.inr (.inl rfl)))
  have tip : Header f (thirdPtr l) 0 :=
    Header.installed d.init.ready (j := cut l + 2) (by cases l <;> decide)
      (by cases l <;> decide) (by cases l <;> rfl) (out.same a d _ (.inr (.inr rfl)))
  have eq := out.heap a d (uncle l + 24) (by cases l <;> decide) (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)
  have fresh : word f (uncle l) 24 = 0 ∧ word f (uncle l) 28 = 0 :=
    d.init.ready.idle (j := cut l / 2 + 1) (by cases l <;> decide) (by cases l <;> decide) eq
  refine .draw (y := uncle l) (by rw [root]; cases l <;> decide) upper (by cases l <;> decide)
    out.draw.cursor (by rw [out.draw.step]; cases l <;> rfl) ?_
  exact .draw (y := thirdPtr l) (by rw [root]; cases l <;> decide) lower (by cases l <;> decide)
    fresh.2 (by rw [fresh.1]; cases l <;> rfl) (.tip (by rw [root]; cases l <;> decide) tip)

theorem Returned.third (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) :
    ∃ g, Steps image f 42 42 g ∧ Kept f g ∧ FreshTip l g (cut l + 2) 2 := by
  have same (off : Word) (ho : off ∈ [0,32,40]) :
      f.getMem (thirdPtr l + off) = s.getMem (thirdPtr l + off) := by
    apply out.frameWord a d _ (.inr (.inr rfl))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl <;> decide
  have arrival := Descent.fresh (j := cut l + 2) (out.path a d) out.pc out.draw.frame out.draw.mode
    out.receipt.toPorts d.init.ready (by cases l <;> decide) (by cases l <;> decide) same
  rw [show LowerFrames.leafIndex l (cut l + 2) = 2 by cases l <;> rfl] at arrival
  exact arrival

#print axioms Returned.path
#print axioms Returned.third
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
