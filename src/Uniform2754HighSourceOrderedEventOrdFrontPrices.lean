import Uniform2754HighSourceOrderedEventOrdFrontBounds

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Fin 4) (endPay : Res → Bool → ℚ)

/-- The front bit is forbidden in the terminal payoff. In the off-site
row on the front day the reference leaves its resolution mass in neither. -/
def frontBack : ℕ → Res → Bool → ℚ
  | 0 => endPay
  | n+1 => fun m c =>
      let d : Fin 4 := ⟨3-n,by omega⟩
      let W := fun b => frontBack n (Function.update m d b)
      if c then (W true false + W (pat d) true)/2
      else frontRow p d (dailyRate k (a+d.val)) (W false false) (W true false) (W false true)

def frontPrices : Table := fun i => frontBack k a pat p endPay (4-i)

theorem front_eq (d : Fin 4) (m : Res) (c : Bool) :
    let V := frontPrices k a pat p endPay
    let W := nextValue V d m
    V d.val m c = if c then (W true false + W (pat d) true)/2
      else frontRow p d (dailyRate k (a+d.val)) (W false false) (W true false) (W false true) := by
  dsimp only [frontPrices,nextValue]
  rw [show 4-d.val = (4-(d.val+1))+1 by omega,frontBack]
  have e : (⟨3-(4-(d.val+1)),by omega⟩ : Fin 4) = d := Fin.ext (by dsimp; omega)
  simp only [e]
  rw [show 3-(4-(d.val+1)) = d.val by omega]

theorem front_nn (hn : ∀ m c, 0 ≤ endPay m c) (n : ℕ) :
    ∀ m c, 0 ≤ frontBack k a pat p endPay n m c := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    intro m c
    rw [frontBack]
    dsimp only
    split
    · exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)
    unfold frontRow dailyRate
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (by split <;> norm_num) (ih _ _)
      exact mul_nonneg (by split <;> norm_num) (by split <;> exact ih _ _)
    exact mul_nonneg (by split <;> norm_num) (ih _ _)

#print axioms front_nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
