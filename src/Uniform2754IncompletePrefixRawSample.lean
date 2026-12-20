import Uniform2754IncompletePrefixRateScale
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

def rawSample (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (y : Bucket q) (d : ℕ) :=
  ∑ z ∈ (Stopped.family k x hn j.isLt).filter
    (fun z => Uniform2754.HighSource.history z.box y), orderedCost univ z.state.rate d

theorem rawAverage (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (d : ℕ) :
    rawMoment k j hn x d = avg (fun y => rawSample k j hn x y d) := by
  simp only [rawMoment,rawSample,avg,sum_filter]
  rw [sum_comm (s:=univ) (t:=Stopped.family k x hn j.isLt),sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [Stopped.Term.weight_eq,probability,avg,div_mul_eq_mul_div,sum_mul]
  simp [Masks.ind,ite_mul]

theorem stoppedAverage (k : Fin 3) (j : Fin 44) (hn : 0 < q) (d : ℕ) :
    avg (fun x : Ticket => Stopped.moment (Stopped.family k x hn j.isLt) d) =
      avg (fun x : Ticket => avg (fun y => rawSample k j hn x y d)) * rateScale k j ^ d := by
  simp only [scaledMoment,rawAverage,avg,sum_mul,div_mul_eq_mul_div]

#print axioms rawAverage
#print axioms stoppedAverage
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
