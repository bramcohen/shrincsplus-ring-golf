import FullTransfer
import TraceExact

namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys exceptional)
open Trio.Joint
noncomputable section

def tracePrice (i : Fin 31) (x : Phys) :=
  Trio.Track.exactBill i x (fun n j => best (Cert.exactMean n) (Trio.rho^j*(Trio.base i*second n)))

theorem traceCover (i : Fin 31) (hi : layer i = 0) (x : Phys) :
    row i x ≤ tracePrice i x :=
  Trio.Track.exactAverage i x (fun n j => best (Cert.exactMean n) (Trio.rho^j*(Trio.base i*second n))) hi

theorem fromTraces (i : Fin 31) (hi : layer i = 0)
    {a b c : ℚ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (wrap : ∀ p, exceptional p → tracePrice i p ≤ b)
    (eight : ∀ p, ¬ exceptional p → internal p → tracePrice i p ≤ c)
    (seven : ∀ p, ¬ exceptional p → ¬ internal p → tracePrice i p ≤ a) :
    TrioCross.amount i (diagCost i) ≤ Cells.weight Windows.G i * ActiveCert.size i *
      ((2034/2048)*(a+3/2048*b) + (14/2048)*(c+3/2048*b)) :=
  transferBound i ha hac hb
    (fun p h => (traceCover i hi p).trans (wrap p h))
    (fun p h k => (traceCover i hi p).trans (eight p h k))
    (fun p h k => (traceCover i hi p).trans (seven p h k))

#print axioms fromTraces
end
end Short2755.Primary.FullGuard
