import Uniform2754IncompleteD1ShiftMask
import Uniform2754IncompleteD1FreshMask
import Uniform2754IncompleteD1DrawWord

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def fastSlot (w t n h x : ℕ) :=
  foldNat (fun j => (x &&& shiftMask w t n h j) <<< j) 5

theorem fastSlotEq {w t : ℕ} (hw : 0 < w) (ht : 0 < t) (n h x : ℕ) :
    fastSlot w t n h x = slotScale w t n h x := by
  simp only [fastSlot,slotScale,stripeScale,shiftMaskEq hw ht]

def fastDraw (w q n h a o x : ℕ) :=
  let y := fastSlot w (q+1) n h x
  let z := if o = 0 then x else if o = 1 then y else fastSlot w (q+1) n (h+1) y
  fastFresh w (q+1) n a z

theorem fastDrawEq {w : ℕ} (hw : 0 < w) (q n h a o x : ℕ) :
    fastDraw w q n h a o x = drawWord w q n h a o x := by
  simp only [fastDraw,fastSlotEq hw (Nat.succ_pos q),fastFreshEq,drawWord,oldWord,pairScale]

#print axioms fastDrawEq
end Uniform2754.D1.Fresh
