import Uniform2754ChainRepairSixBook
import Uniform2754ChainRepairFoldInt
import Uniform2754ChainRepairCoverInt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Fees Visits
def high (n a : ℕ) := if a<16 then a else n
def low (a : ℕ) := if a<16 then a else 16

def maxStore (a : ℕ) (X : Sheet) (j : ℕ) := maxN (fun i => X i j) (a+1)
def maxBill (s q z lo hi : ℕ) (j l : ℕ) :=
  maxN (fun b => maxN (fun m => factor s q z (lo+b) m j l) 16) (hi-lo+1)

def coupon (n s q z : ℕ) (X : Sheet) : Fees.Cap where
  width a := high n a
  cost a j := norm (maxStore (high n a) X j)
  weights a x := (maxBill s q z (low a) (high n a) x.1 x.2:ℚ) / factorialRate

theorem couponOK (n s q z : ℕ) (X : Sheet) (a : ℕ) (p : a≤n) :
    let P := coupon n s q z X
    Fees.Group (P.width a) (P.cost a) (P.weights a) (cash X) (simpleRates s q z) a := by
  have g : a≤high n a := by unfold high;split <;> omega
  have b : low a≤a := by unfold low;split <;> omega
  refine ⟨g,?_,?_,?_⟩
  · intro i h j
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (maxNge (fun i => X i j) i (high n a+1) (by change i≤high n a at h;omega))) (Nat.cast_nonneg _)
  · intro x _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro M x _
  rw [factorEq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  let F := fun i => maxN (fun m => factor s q z (low a+i) m x.1 x.2) 16
  refine le_trans ?_ (maxNge F (a-low a) (high n a-low a+1) (by omega))
  unfold F
  rw [Nat.add_sub_of_le b]
  exact maxNge (fun m => factor s q z a m x.1 x.2) (tag M) 16 (masks.symm M).isLt

def large (n s q z : ℕ) (X : Sheet) (a h : ℕ) :=
  let A := high n a
  bundle s A h (maxBill s q z (low a) A) (maxStore A X)

theorem largeEq (n s q z : ℕ) (X : Sheet) (a N : ℕ) :
    bulky (coupon n s q z X) s N a =
      norm (large n s q z X a (N-a))/denom s (high n a) :=
  upperEq s (high n a) (N-a) (maxBill s q z (low a) (high n a)) (maxStore (high n a) X)

def small (j : Fin 11) (q z : ℕ) (X : Sheet) : Profile :=
  fun N k d =>
    let a := k+d
    let s := 4*j.val
    totalPrice (mode j 5 a) k d (denom s a) (individual s q z N a X)

theorem smallGood (j : Fin 11) (q z N k d : ℕ) (X : Sheet)
    (r : gridOK (mode j 5 (k+d)) k d) :
    chart j 5 (Fees.price (simpleRates (4*j.val) q z) (4*j.val) (cash X)) N k d ≤
      paid (small j q z X) N k d := by
  refine smallBound j 5 N k d _ _ _ r (denomPos (4*j.val) (k+d)) ?_
  intro i w M
  exact (individualEq (4*j.val) q z N (k+d) i X M w).le
#print axioms smallGood

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

