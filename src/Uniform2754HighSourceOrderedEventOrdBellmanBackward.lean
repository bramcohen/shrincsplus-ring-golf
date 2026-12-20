import Uniform2754HighSourceOrderedEventOrdBellmanTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (endPay : Res → Bool → ℚ)

/-- n is the number of days left in the block. -/
def backward : ℕ → Res → Bool → ℚ
  | 0 => endPay
  | n+1 => fun m c =>
      let d : Fin 4 := ⟨3-n,by omega⟩
      let W := fun b => backward n (Function.update m d b)
      let f := dailyRate k (a+d.val)
      if c then (W true false + W (pat d) true)/2
      else (1-3*f)*W false false + 2*f*W true false + f*W false true

def prices : Table := fun i => backward k a pat endPay (4-i)

theorem prices_eq (d : Fin 4) (m : Res) (c : Bool) :
    let V := prices k a pat endPay
    let W := nextValue V d m
    let f := dailyRate k (a+d.val)
    V d.val m c = if c then (W true false + W (pat d) true)/2
      else (1-3*f)*W false false + 2*f*W true false + f*W false true := by
  dsimp only [prices,nextValue]
  rw [show 4-d.val = (4-(d.val+1))+1 by omega,backward]
  have e : (⟨3-(4-(d.val+1)),by omega⟩ : Fin 4) = d := Fin.ext (by dsimp; omega)
  simp only [e]
  rw [show 3-(4-(d.val+1)) = d.val by omega]

/-- Check just the two continuation comparisons for each row. -/
def Checks : Prop :=
  ∀ d m, let W := nextValue (prices k a pat endPay) d m
         W false false ≤ W true false ∧ W false false ≤ W false true

theorem prices_rows (h : Checks k a pat endPay) :
    Rows k a (prices k a pat endPay) pat where
  hit d m := (h d m).1
  entry d m := (h d m).2
  away d m := (prices_eq k a pat endPay d m false).symm.le
  here d m := (prices_eq k a pat endPay d m true).symm.le

#print axioms prices_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
