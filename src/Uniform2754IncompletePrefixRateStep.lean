import Uniform2754IncompletePrefixScalarColumns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout

abbrev FeeVector := ℕ → ℚ

def pushFee (r : ℚ) (f : FeeVector) : FeeVector
  | 0 => f 0
  | d+1 => f (d+1) + (d+1:ℚ)*r*f d

theorem feeCommute (r s : ℚ) : Function.Commute (pushFee r) (pushFee s) := by
  intro f
  funext d
  match d with
  | 0 => rfl
  | 1 => simp only [pushFee]; ring
  | d+2 => simp only [pushFee]; ring

def emptyFees : FeeVector := fun d => if d = 0 then 1 else 0

theorem orderedNil (r : Fin q → ℚ) : orderedCost ∅ r = emptyFees := by
  funext d
  cases d with
  | zero => simp [orderedCost,subsetCost,emptyFees]
  | succ d =>
    rw [orderedCost,subsetCost,powersetCard_eq_empty.mpr (by simp)]
    simp [emptyFees]

theorem orderedStep (r : Fin q → ℚ) {a : Fin q} {s : Finset (Fin q)} (ha : a ∉ s) :
    orderedCost (insert a s) r = pushFee (r a) (orderedCost s r) := by
  funext d
  cases d with
  | zero => simp [pushFee,orderedCost,subsetCost]
  | succ d => exact markerUpdate s r ha d

#print axioms feeCommute
#print axioms orderedNil
#print axioms orderedStep
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
