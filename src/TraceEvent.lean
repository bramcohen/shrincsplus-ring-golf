import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def groupedEvent (p : Pattern) (y b : ℕ) : Event :=
 if e : p.rest=2*(p.rest/2) then
  if p.marks = [] → p.same=true then
   finalBit p (p.rest/2) (finish p.start p.marks) y b e
  else unmarked y b
 else ordinary p
def event (x : Phys) (t : Trace) : Event :=
 match t.endAlias with
 | none => ordinary (profile x t)
 | some (y,b) => groupedEvent (profile x t) y b
end
end Short2755.Primary.Trio.Track
