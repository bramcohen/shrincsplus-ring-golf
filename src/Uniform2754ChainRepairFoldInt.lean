import Uniform2754ChainRepairTensorInt
import Uniform2754ChainRepairReserveInt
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

open Fees Visits

def minor (F : ℕ → ℕ → ℕ) :=
  FastRows.acc (fun j => FastRows.acc (F j) (j+1)) 9

theorem minorEq (F : ℕ → ℕ → ℕ) :
    minor F = ∑ x∈indices,F x.1 x.2 := by
  simp only [minor,accFast,acc_eq,indices,sum_sigma]

def denom (s a : ℕ) := radixFee s ^ a * factorialRate

theorem denomPos (s a : ℕ) : 0<denom s a :=
  Nat.mul_pos (pow_pos (feePos _) _) (pow_pos scalePositive _)

def bundle (s a h : ℕ) (T : Sheet) (X : ℕ → ℕ) :=
  minor (fun j l => shift s a h X j l * T j l)

def individual (s q z N a : ℕ) (X : Sheet) : Page :=
  fun i m => bundle s (a-i) (N-a) (factor s q z a m) (X i) * radixFee s^i

theorem individualEq (s q z N a i : ℕ) (X : Sheet) (M : Set4) (u : i≤a) :
    Fees.price (simpleRates s q z) s (cash X) N a i M =
    norm (individual s q z N a X i (tag M))/denom s a := by
  rw [individual,bundle,minorEq,sum_mul,denom,norm,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [factorEq,shiftEqual _ _ _ _ _ _ _ u,norm]
  push_cast
  ring

theorem upperEq (s a h : ℕ) (T : Sheet) (X : ℕ → ℕ) :
    Fees.upperPrice s a h (fun i => norm (X i))
      (fun x => (T x.1 x.2:ℚ)/factorialRate) =
    norm (bundle s a h T X)/denom s a := by
  rw [bundle,minorEq,denom,norm,Nat.cast_sum,sum_div,sum_div]
  refine sum_congr rfl fun x _ => ?_
  have e : topTail s a h (fun i => norm (X i)) x.1 x.2 =
      norm (shift s a h X x.1 x.2)/(radixFee s:ℚ)^a := by
    unfold topTail
    rw [show (fun _ i => norm (X i))=cash (fun _ => X) from rfl, reuseEq, Nat.sub_zero]
    simp only [shift,norm,Nat.cast_mul,mul_div_assoc]
  rw [e,norm]
  push_cast
  ring
#print axioms individualEq
#print axioms upperEq

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

