import Alias29ContactsPairConvolve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

def paySum (n D : ℕ) (Q : ℕ → ℕ) :=
  ∑ d ∈ range (n+1), Q d * D^(n-d)

theorem payShift (n m D : ℕ) (Q : ℕ → ℕ) (h : n ≤ m) :
    paySum n D Q * D^(m-n) = ∑ d ∈ range (n+1), Q d * D^(m-d) := by
  rw [paySum,sum_mul]
  apply sum_congr rfl
  intro d y
  have p := mem_range.mp y
  rw [mul_assoc,←pow_add,show n-d+(m-n)=m-d by omega]

theorem factorHead (b q D : ℕ) (w : Window) (d : ℕ) (h : w.k+d ≤ q) :
    costUnit b (w.k+d) * rowCost b q D w d = D^(q-d) * costUnit b q := by
  unfold costUnit rowCost
  have z : (16*radix b)^(q+1) = (16*radix b)^(w.k+d+1)*(16*radix b)^(q-(w.k+d)) := by
    rw [←pow_add,show w.k+d+1+(q-(w.k+d))=q+1 by omega]
  rw [z]
  ring

variable (u b q D R Z : ℕ) (w : Window) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
theorem aggregateRow (v : w.k+w.x≤q) (Q : ℕ → ℕ) (C : ℕ)
    (p : ∀ d, d≤q-w.k-w.x →
      rowHead u b q R Z w i j B cut d ≤ Q d * costUnit b (w.k+d))
    (e : paySum (q-w.k-w.x) D Q ≤ C * D^(q-w.k-w.x)) :
    fusedRow u b q D R Z w i j B cut ≤ C * fusedDen b q D := by
  let n := q-w.k-w.x
  rw [collectRow _ _ _ _ _ _ _ _ _ _ _ v]
  calc
    _ ≤ (∑ d ∈ range (n+1), Q d * D^(q-d)) * costUnit b q := by
      rw [sum_mul]
      apply sum_le_sum
      intro d y
      have l : d≤q-w.k-w.x := Nat.le_of_lt_succ (mem_range.mp y)
      apply le_trans (Nat.mul_le_mul_right _ (p d l))
      rw [mul_assoc,factorHead _ _ _ _ _ (by omega),mul_assoc]
    _ ≤ _ := by
      rw [←payShift _ _ _ _ (by unfold n;omega : n≤q)]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))
      rw [fusedDen,mul_assoc C,←pow_add,Nat.add_sub_of_le (by unfold n;omega : n≤q),mul_assoc]

theorem weightedRow (v : w.k+w.x≤q) (h : ∀ d, orderedBill (B d)) (C : ℕ)
    (e : paySum (q-w.k-w.x) D (quoteStep u b q R Z w i j B cut) ≤ C * D^(q-w.k-w.x)) :
    fusedRow u b q D R Z w i j B cut ≤ C * fusedDen b q D :=
  aggregateRow u b q D R Z w i j B cut v _ C (fun d _ => oneHead _ _ _ _ _ _ _ _ _ _ _ (h d)) e
#print axioms weightedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
