import PairFinish
import PairUse
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared

theorem guardValues : GuardValues := fun n hn => (Cert.Pair.actualColumns n hn).2

variable (i : Fin 31) (B : Fin (load i) → Rank.Path)
    (R : Matrix (load i)) (p : Phys)

theorem pairLookup (j k : Fin 512) : GG i B j k =
    if j = k then tabSecond (occupancy i B j)
    else Cert.exactMean (occupancy i B j) * Cert.exactMean (occupancy i B k) :=
  guardPair guardValues i B j k

theorem feeLookup : fee (number i B R p) (Trio.direct i B R p) =
    best (Trio.direct i B R p * Cert.exactMean (number i B R p))
      ((Trio.direct i B R p)^2 * tabSecond (number i B R p)) :=
  guardFee guardValues i B R p

theorem trimLookup : trimmed i B R p =
    tilt (Trio.direct i B R p * Cert.exactMean (number i B R p))
      ((Trio.direct i B R p)^2 * tabSecond (number i B R p)) * Trio.direct i B R p :=
  guardTrim guardValues i B R p

theorem repairLookup (f g : Phys → ℚ) : repairSelf i B f g =
    (∑ q, (f q ^ 2 - g q ^ 2) * tabSecond (occupancy i B (dest i q))) / (4*d .equal) :=
  guardRepair guardValues i B f g

theorem traceLookup : tracePrice i p =
    Trio.Track.exactBill i p (fun n j => best (Cert.exactMean n)
      (Trio.rho^j*(Trio.base i*tabSecond n))) :=
  guardTrace guardValues i p

#print axioms pairLookup
#print axioms feeLookup
#print axioms trimLookup
#print axioms repairLookup
#print axioms traceLookup
end
end Short2755.Primary.FullGuard
