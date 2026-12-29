import SignLogHT3SlotSigner2752

/-! See SignLogHT3LowPrice2752. -/
namespace Alias29.U2752.SignerLog.HT3Return.Low
open HT3
open FixedBatch.Slot (fill fill_step)
set_option autoImplicit false
set_option maxHeartbeats 700000

def tri (n : Nat) := n*(n-1)/2

theorem tri_step (n : Nat) : tri (n+1) = tri n + n := by
  unfold tri
  have e : (n+1)*n = n*(n-1) + 2*n := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  rw [Nat.add_sub_cancel,e]
  omega

theorem fill_bound {c n : Nat} (le : n ≤ c) :
    fill c n + 17*(c-n) + 8*tri n ≤ 8*tri c + 1500*(c-n) := by
  induction le using Nat.decreasingInduction with
  | self => simp [fill]
  | of_succ n lt ih =>
    rw [fill_step lt]
    rw [tri_step] at ih
    omega

def node (c n : Nat) :=
  8*(tri (2*c)-tri n) + 8*(c*c) + 1500*(3*c-n)

def phi (z : FrameFive.Sizes) :=
  node 7183 z.k + node 7183 z.r + node 1492 z.old4 + node 1492 z.old5 +
    9*(7183^2+1492^2)

def blocks (z : FrameFive.Sizes) :=
  (2*7183-z.k) + (2*7183-z.r) + (2*1492-z.old4) + (2*1492-z.old5)

theorem node_bound {c n : Nat} (le : n ≤ c) :
    node c c + fill c n + 17*(c-n) ≤ node c n := by
  have pay := fill_bound le
  have mono : tri c ≤ tri (2*c) :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  unfold node
  omega

theorem reserve (z : FrameFive.Sizes) :
    Resume.blocks z ≤ blocks z ∧
    Resume.fivePrice z.k z.r z.old4 + 17 * Resume.blocks z ≤ phi z + 190000000 := by
  have two := z.two
  have three := z.three
  have four := z.four
  have five := z.five
  constructor
  · unfold blocks Resume.blocks
    omega
  have a := node_bound two
  have b := node_bound three
  have c := node_bound four
  have d := node_bound five
  have init : node 7183 7183 + node 7183 7183 + node 1492 1492 + node 1492 1492 +
      9*(7183^2+1492^2) = 2689236697 := by decide
  unfold phi Resume.blocks Resume.fivePrice Resume.pendingPrice Resume.fourPrice
    Resume.threePrice Resume.twoPrice FixedBatch.Slot.drain
  simp only [Resume.Level.cap]
  omega

#print axioms tri_step
#print axioms fill_bound
#print axioms node_bound
#print axioms reserve
end Alias29.U2752.SignerLog.HT3Return.Low
