import Uniform2754IncompletePrefixPopulation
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

namespace Stem

theorem targetAverage {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) :
    probability P = avg (fun x : B => probability (fun a => P (a,x))) := by
  rw [probability,avgProd]
  unfold probability avg
  rw [←sum_div,←sum_div,sum_comm]
  ring

#print axioms targetAverage
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
