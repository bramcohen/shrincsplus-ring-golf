import Uniform2754IncompleteD1DrawWord

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below)

/-- Extract the contribution from a particular source column. A fresh draw
beyond the end of the population has zero weight. -/
def drawOut (w q n h a o x d c : ℕ) :=
  if c+a ≤ q then digit w (d*(q+1)+(c+a)) (drawWord w q n h a o x) else 0

theorem drawNorm {w q n d c b x : ℕ} (small : q ≤ 28) (pad : b+10 ≤ w)
    (src : Below w (2^b) x) (hd : d < n) (hc : c ≤ q)
    (h a o : ℕ) (ho : o ≤ 2) (m v : ℕ) (entry : m * digit w (d*(q+1)+c) x = slotNorm q c v) :
    m * drawOut w q n h a o x d c =
      slotNorm q (c+a) ((q-c).descFactorial a * ((c-h).descFactorial o * v)) := by
  rw [drawOut,freshNorm hc]
  split
  next fit =>
    rw [drawRead small pad src hd fit h a o ho,if_pos (by omega),Nat.add_sub_cancel,mul_left_comm m,entry,
      slotNorm,slotNorm,mul_left_comm]
  exact mul_zero _

#print axioms drawNorm
end Uniform2754.D1.Fresh
