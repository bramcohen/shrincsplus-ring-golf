import Uniform2754ChainRepairLayoutBins
import Uniform2754ChainRepairPrecision
import Uniform2754ChainRepairGrossLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

def meter : ℕ := 1020^5
def guardWord (a b : ℕ) :=
  if a+b≤4 then FastEnd.bill a b * 1020^(4-(a+b)) else 0

theorem guardEq (a b : ℕ) : unitFee a b = (guardWord a b:ℚ)/meter := by
  rw [unitFee,guardWord]
  split
  · have t : FastEnd.bill a b=invoice a b := rfl
    have w : (1020:ℚ)^5=1020^(4-(a+b))*1020^(1+a+b) := by
      rw [←pow_add,show 4-(a+b)+(1+a+b)=5 by omega]
    rw [meter,merged,t,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    push_cast
    rw [w]
    field_simp
  simp

def contribution (i l a b r : ℕ) :=
  FastEnd.comb i a * FastEnd.comb l b * guardWord a b *
    (Data.ways r (l-b)*FastEnd.fac (l-b))

def guard (i l r : ℕ) :=
  U * FastRows.acc (fun a => FastRows.acc (fun b => contribution i l a b r)
    (min l (4-a)+1)) (min i 4+1)

theorem guardExpand (i l r : ℕ) :
    guard i l r = U * ∑ a∈range (i+1),∑ b∈range (l+1),contribution i l a b r := by
  simp only [guard,accFast,acc_eq]
  apply congrArg (U * ·)
  refine Eq.trans (b:=∑ a∈range (min i 4+1),∑ b∈range (l+1),contribution i l a b r) ?_ ?_
  · refine sum_congr rfl fun a _ => sum_subset (range_mono (by omega)) ?_
    intro b hb z
    simp only [mem_range] at hb z
    simp [contribution,guardWord,show ¬a+b≤4 by omega]
  apply sum_subset (range_mono (by omega))
  intro a v e
  simp only [mem_range] at v e
  exact sum_eq_zero fun b _ => by simp [contribution,guardWord,show ¬a+b≤4 by omega]

theorem endEq (i l r : ℕ) : endFare i l r=norm (guard i l r)/meter := by
  have h : (0:ℚ)<U := by norm_num [U]
  rw [norm,guardExpand,Nat.cast_mul,mul_div_cancel_left₀ _ (ne_of_gt h)]
  simp only [Nat.cast_sum,sum_div,endFare]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [contribution,combEq8,combEq8,Data.waysEq,waysEq8 (l-b) _ _ le_rfl,facEq8,polyPrice,guardEq]
  push_cast
  ring
#print axioms endEq

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

