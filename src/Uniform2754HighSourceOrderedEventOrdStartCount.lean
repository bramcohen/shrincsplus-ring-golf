import Uniform2754HighSourceOrderedEventOrdStartOwner
import Uniform2754HighSourceOrderedEventOrdBinomialSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (n : ℕ)

def initialWeights := binWeight (1-initialRate k) (initialRate k) n

theorem initial_cons (y : Ticket) (ys : Helpers n) :
    atCount k 0 (x, (Fin.cons y ys : Helpers (n+1))) =
      (decide (onS k x y 0)).toNat + atCount k 0 (x,ys) := by
  unfold atCount
  rw [List.ofFn_succ]
  by_cases h : onS k x y 0 <;> simp [h,Nat.add_comm]

theorem initial_fixed (F : ℕ → ℚ) :
    avg (fun y : Helpers n => F (atCount k 0 (x,y))) =
      countPay n (initialWeights k n) F := by
  induction n generalizing F with
  | zero => simp [atCount,initialWeights,countPay,binWeight,avgConst]
  | succ n ih =>
    rw [avg_head (X := Ticket) (n := n)]
    have he : ∀ y, avg (fun ys : Helpers n =>
        F (atCount k 0 (x,(Fin.cons y ys : Helpers (n+1))))) =
        countPay n (initialWeights k n) (fun j => F ((decide (onS k x y 0)).toNat+j)) := by
      intro y
      simp only [initial_cons]
      exact ih (fun j => F ((decide (onS k x y 0)).toNat+j))
    simp_rw [he]
    rw [initial_bool k x (fun c => countPay n (initialWeights k n) (fun j => F (c.toNat+j)))]
    simp only [Bool.toNat_false,Bool.toNat_true,zero_add,initialWeights,binPay_step]

theorem initial_avg (F : ℕ → ℚ) :
    avg (fun z : Population n => F (atCount k 0 z)) =
      countPay n (initialWeights k n) F := by
  rw [avgProd]
  simp only [initial_fixed,avgConst]

#print axioms initial_avg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
