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

def rateScale (k : Fin 3) (j : Fin 44) := degreeScale k.val (j.val+1)/2048

def rawMoment (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (d : ℕ) :=
  ∑ z ∈ Stopped.family k x hn j.isLt, z.weight * orderedCost univ z.state.rate d

theorem scaledMoment (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (d : ℕ) :
    Stopped.moment (Stopped.family k x hn j.isLt) d = rawMoment k j hn x d * rateScale k j ^ d := by
  rw [Stopped.moment,rawMoment,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_assoc]
  exact congrArg (z.weight * ·) (scaleProd univ z.state.rate (rateScale k j) d)

theorem storedRaw (k : Fin 3) (j : Fin 44) (hn : 0 < q) (M : ℕ → ℚ≥0) :
    Stored j k hn M ↔ ∀ d ≤ q,
      avg (fun x => rawMoment k j hn x d) * rateScale k j ^ d ≤ (M d : ℚ) := by
  unfold Stored
  simp only [scaledMoment,avg,←sum_mul,div_mul_eq_mul_div]

#print axioms scaledMoment
#print axioms storedRaw
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
