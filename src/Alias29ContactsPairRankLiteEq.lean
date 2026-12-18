import Alias29ContactsPairRankCompute
import Alias29ContactsPairRankLite
import Alias29FastValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

theorem projectAllLite (b : ℕ) : FastEnd.projectAll b=projectAll b := by
  rw [FastEnd.projectAll,accFast]
  rfl
theorem massLite : FastEnd.fastMass=fastMass := by
  funext b x y z w
  simp only [FastEnd.fastMass,fastMass,projChunk,FastEnd.projChunk,projectAllLite]
theorem totalLite : PairLite.totalCost = projectTotal := by
  funext b f
  simp only [PairLite.totalCost,projectTotal,totalFast,massLite]
theorem fallLite (n a : ℕ) : PairLite.fall n a = n.descFactorial a := by
  induction a with
  | zero => rfl
  | succ j ih => rw [PairLite.fall,Nat.descFactorial_succ,ih]

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m d : Masks.Mask)
theorem termLite (x y z w : ℕ) :
    PairLite.calcTerm u b k n v R m x y z w = calcTerm u b k n v R m x y z w := by
  simp only [PairLite.calcTerm,calcTerm,PairLite.center,center,PairLite.offer0,offer0,
    PairLite.offer1,offer1,PairLite.offer2,offer2,PairLite.offer3,offer3,fallLite,cntFast]
  rfl
theorem sumLite :
    PairLite.calcSum u b k n v R m d = rankEval u b k n v R m d := by
  rw [calcSumEq]
  simp only [PairLite.calcSum,calcSum,totalLite,termLite]
  rfl
#print axioms sumLite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
