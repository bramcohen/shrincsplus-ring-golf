import Uniform2754IncompletePrefixPattern
import Uniform2754IncompletePrefixLayoutRates
import Uniform2754IncompletePrefixUnused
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

theorem indexRange (ys : List (Fin q)) (nd : ys.Nodup) :
    ys.map (fun i => ys.idxOf i) = List.range ys.length := by
  apply List.ext_getElem
  · simp
  intro i hi _
  have hi' : i < ys.length := by simpa using hi
  rw [List.getElem_map,List.getElem_range]
  exact nd.idxOf_getElem i hi'

theorem rankOrder (d : ↥(catalog j k L q)) :
    (plain d).old.map (fun i => (plain d).old.idxOf i) =
      List.range (plan d).pattern.degree := by
  have nd : (plain d).old.Nodup := by
    simp [Source.old,Uniform2754.HighSource.names,List.nodup_dedup]
  rw [indexRange _ nd]
  exact congrArg List.range (nameLength (plain d).marks).symm

#print axioms rankOrder
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
