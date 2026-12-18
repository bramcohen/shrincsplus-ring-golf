import Uniform2754ChainRepairPrecision
import Uniform2754ChainRepairCatalogue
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

abbrev Page := ℕ → ℕ → ℕ
def tag (M : Set4) := (masks.symm M).val

def mulPage (W A : Page) (a : ℕ) :=
  FastRows.acc (fun i => FastRows.acc (fun m => W i m*A i m) 16) (a+1)

theorem mulPageEq (W A : Page) (a : ℕ) :
    mulPage W A a = ∑ i∈range (a+1),∑ M : Set4,W i (tag M) * A i (tag M) := by
  rw [mulPage,accFast,acc_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [acc_eq,←Fin.sum_univ_eq_sum_range,sumMasks]
  simp [tag]

def take (x : Source) (k d D : ℕ) (A : Page) :=
  ceilQ (mulPage (cell (2^144) (Data.stored x k d)) A (k+d)) (divisor x k d*D)

def gridOK (x : Source) (k d : ℕ) :=
  VerifyGrid x k d (2^144) (field (2^144) (Data.stored x k d))

theorem takeBound (j : Fin 11) (c N k d D : ℕ) (A : Page)
    (P : Ask) (v : gridOK (mode j c (k+d)) k d) (g : 0<D)
    (w : ∀ i≤k+d,∀ M S,Visits.covers (mode j c (k+d)) k M S →
         P N (k+d) i S ≤ norm (A i (tag M))/D) :
    chart j c P N k d ≤ norm (take (mode j c (k+d)) k d D A) := by
  have z := rankTest j c N k d (2^144) _ (fun i M => norm (A i (tag M))/D) P v w
  refine z.trans ?_
  let x := mode j c (k+d)
  refine le_trans ?_ (upperScaled _ _ (Nat.mul_pos (dividePos x k d) g))
  rw [mulPageEq]
  apply le_of_eq
  simp only [norm,Nat.cast_mul,Nat.cast_sum,field,tag,←mul_div_assoc,←sum_div]
  ring
#print axioms takeBound

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

