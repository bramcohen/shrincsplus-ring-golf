import PairCombine
import RepairLedger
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

def tabSecond (n : ℕ) : ℚ := Cert.Pair.secondNum n / (1020:ℚ)^(n+2)
def GuardValues := ∀ n ≤ 27, second n = tabSecond n

variable (hv : GuardValues) (i : Fin 31) (B : Fin (load i) → Rank.Path)
    (R : Matrix (load i)) (p : Phys)
include hv

theorem guardPair (j k : Fin 512) : GG i B j k =
    if j = k then tabSecond (occupancy i B j)
    else Cert.exactMean (occupancy i B j) * Cert.exactMean (occupancy i B k) := by
  have bound (v : Fin 512) : occupancy i B v ≤ 27 := Cert.countBound i _ _
  unfold GG Rank.G
  rw [Cert.actual _ (bound j),Cert.actual _ (bound k),←hv _ (bound j)]
  simp only [second,pow_two]

theorem guardFee : fee (number i B R p) (Trio.direct i B R p) =
    best (Trio.direct i B R p * Cert.exactMean (number i B R p))
      ((Trio.direct i B R p)^2 * tabSecond (number i B R p)) := by
  rw [fee,hv _ (show number i B R p ≤ 27 from Cert.countBound _ _ _)]

theorem guardTrim : trimmed i B R p =
    tilt (Trio.direct i B R p * Cert.exactMean (number i B R p))
      ((Trio.direct i B R p)^2 * tabSecond (number i B R p)) * Trio.direct i B R p := by
  rw [trimmed,multiplier,hv _ (show number i B R p ≤ 27 from Cert.countBound _ _ _)]

theorem guardRepair (f g : Phys → ℚ) : repairSelf i B f g =
    (∑ q, (f q ^ 2 - g q ^ 2) * tabSecond (occupancy i B (dest i q))) / (4*d .equal) := by
  unfold repairSelf
  congr 1
  apply sum_congr rfl
  intro q _
  rw [hv _ (show occupancy i B (dest i q) ≤ 27 from Cert.countBound _ _ _)]

theorem guardTrace : tracePrice i p =
    Trio.Track.exactBill i p (fun n j => best (Cert.exactMean n)
      (Trio.rho^j*(Trio.base i*tabSecond n))) := by
  unfold tracePrice Trio.Track.exactBill
  apply sum_congr rfl
  intro w _
  unfold Trio.Track.price Trio.Track.value
  simp only [hv _ (show occupancy i (Trio.Track.replay i p w) (dest i p) ≤ 27 from Cert.countBound _ _ _)]

#print axioms guardTrace
#print axioms guardRepair
end
end Short2755.Primary.FullGuard
