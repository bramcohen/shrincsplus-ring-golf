import Uniform2754ChainRepairSixLimit
import Uniform2754ChainRepairPrecision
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

open Fees
def sumChoices (s : ℕ) (d : Fin 4) (f : Fees.Choice → ℕ) :=
  FastRows.acc (fun i =>
    let j : Fin 7 := ⟨i%7,Nat.mod_lt i (by decide)⟩
    if i+1<Wide.Repair.cut s d then f (j,true)+f (j,false) else 0) 7

theorem sumChoicesEq (s : ℕ) (d : Fin 4) (f : Fees.Choice → ℕ) :
    sumChoices s d f = ∑ p∈Fees.active s d,f p := by
  rw [sumChoices,accFast,acc_eq,←Fin.sum_univ_eq_sum_range,
    Fees.active,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [Nat.mod_eq_of_lt i.isLt,Fin.eta]
  split <;> simp_all

def payPair (s : ℕ) (d : Fin 4) (g t i : ℕ) (p : Fees.Choice) :=
  if g≤due (Wide.Repair.cut s d) p.1 then single (pay s d g p) t i else
    sumChoices s d (fun u => pair (pay s d g p)
      (pay s d (g-due (Wide.Repair.cut s d) p.1) u) t i)

def slot (s : ℕ) (d : Fin 4) (g t i : ℕ) :=
  if g=0 then (if t=0 ∧ i=0 then Fees.scale else 0)
  else single (initialPay s d) t i + sumChoices s d (payPair s d g t i)

theorem slotEq (s : ℕ) (d : Fin 4) (g t i : ℕ) :
    slot s d g t i = Fees.limit s d g t i := by
  rw [slot,Fees.limit,sumChoicesEq]
  split
  · rfl
  refine congrArg (_ + ·) (sum_congr rfl fun p _ => ?_)
  rw [payPair,part,sumChoicesEq,gapEq]

def coef (s q z : ℕ) (d : Fin 4) (a t i : ℕ) :=
  slot s d (Wide.Repair.quota s q z d a) t i

theorem coefEq (s q z : ℕ) (d : Fin 4) (a t i : ℕ) :
    simpleRates s q z d a t i=(coef s q z d a t i:ℚ)/Fees.scale := by
  rw [coef,slotEq]; rfl
#print axioms coefEq

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

