import Uniform2754IncompletePrefixSingleFrame
import Uniform2754IncompletePrefixAllRows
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
variable {ι : Type} {S : Finset ι} {f : ι → FrameOf}

theorem frameMoment (j : Fin 44) (k : Fin 3) (hn : 0 < q) (m : ℕ)
    (inj : Set.InjOn f (↑S : Set ι)) :
    ∑ u ∈ S, (physicalRows j k hn (f u)).moment m ≤ (allRows j k hn).moment m := by
  rw [allMoment]
  have eq (u : ι) : (physicalRows j k hn (f u)).moment m =
      avg (fun x : Ticket => ∑ z ∈ Stopped.family k x hn j.isLt,
        sliceWeight j k x (f u) z * orderedCost univ z.state.fee m) :=
    rowSum j k hn (f u) (fun r => orderedCost univ r m)
  simp_rw [eq]
  unfold avg
  rw [←sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  rw [sum_comm,Stopped.moment]
  refine sum_le_sum fun z _ => ?_
  rw [←sum_mul]
  refine mul_le_mul_of_nonneg_right (singleFrame inj x z) ?_
  unfold orderedCost subsetCost
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun i _ => z.state.nn i)

#print axioms frameMoment
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
