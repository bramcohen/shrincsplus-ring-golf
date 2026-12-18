import Alias29ContactsPairDegrees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
variable (u b q D R Z : ℕ) (w : Window) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def rowHead (d : ℕ) :=
  ∑ e ∈ range (d+1), unpack R Z (slotIndex q d e) *
    subtotal u b q w i j (lanes e (d-e)) (B d) (decide (cut≤w.k+d))
def rowCost (d : ℕ) :=
  D^(q-d) * (16*radix b)^(q-(w.k+d))

theorem collectRow (V : w.k+w.x ≤ q) :
    fusedRow u b q D R Z w i j B cut =
    ∑ d ∈ range (q-w.k-w.x+1),
      rowHead u b q R Z w i j B cut d * rowCost b q D w d := by
  let f (e l : ℕ) := unpack R Z (e+(q+1)*l)*fusedSub u b q D w i j B cut e l
  have h : fusedRow u b q D R Z w i j B cut =
      ∑ n ∈ range ((q+1)^2), f (n%(q+1)) (n/(q+1)) := by
    simp only [fusedRow,f,Nat.mod_add_div]
  have z (e l) (m : q-w.k-w.x < e+l) : f e l=0 := by
    unfold f; rw [fusedSub,if_neg (by omega),mul_zero]
  rw [h,collectSlots q (q-w.k-w.x) (by omega) f z]
  apply sum_congr rfl
  intro d y
  rw [rowHead,sum_mul]
  apply sum_congr rfl
  intro e t
  simp only [mem_range] at t y
  have l : w.k+w.x+e+(d-e)≤q := by omega
  simp only [f,fusedSub,if_pos l,slotIndex,rowCost,show e+(d-e)=d by omega,
    show w.k+e+(d-e)=w.k+d by omega]
  ring

def quoteAt (d e : ℕ) :=
  riseDiv (rowsOf u b q w i j (lanes e (d-e)) (B d) (decide (cut≤w.k+d))) (costUnit b (w.k+d))
def quoteStep (d : ℕ) :=
  ∑ e ∈ range (d+1), unpack R Z (slotIndex q d e) * quoteAt u b q w i j B cut d e
theorem oneHead (d : ℕ) (v : orderedBill (B d)) :
    rowHead u b q R Z w i j B cut d ≤ quoteStep u b q R Z w i j B cut d * costUnit b (w.k+d) := by
  rw [rowHead,quoteStep,sum_mul]
  apply sum_le_sum
  intro e _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have h := (limits b).1
  exact (channelUpper _ _ _ _ _ _ _ _ _ v).trans
    (riseDiv_le _ _ (by unfold costUnit;positivity))
#print axioms oneHead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
