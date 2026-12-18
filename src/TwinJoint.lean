import TrioLatestFinish
import SiblingPool
import TwinKernel
import LatePairs
namespace Short2755.Primary.Trio.Track.Sibling
open Windows Credit Coverage Finset TrioCross
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

def twinRaw (i : Fin 31) (seven : Bool) :=
  Block.total (load i) seven (pulseKernel (load i) seven) (lastCurve i)
def twinAllowance (i : Fin 31) := combined i (twinRaw i) (borderFee i)
theorem twinUpper (i : Fin 31) (hi : layer i=0) (small : load i ≤ 18) :
    TrioCross.amount i (allCoins FullGuard.keep i) ≤ twinAllowance i := by
  apply pool i hi small
  intro p h
  have t := targets p (aliasSide p) h (fun u => of_decide_eq_true u)
  exact pays i p _ _ hi small (pulseReady _ _ _ t) t
#print axioms twinUpper
end
end Short2755.Primary.Trio.Track.Sibling

namespace Short2755.Primary.FullGuard
open Finset TrioCross RootGame.AllRows Trio.Track.Sibling
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
attribute [local irreducible] twinAllowance

def pulseCross :=
  (∑ i ∈ others, interactions i) +
    ((twinAllowance 6 + twinAllowance 7 + twinAllowance 8) + ((pairedTotal 6 + pairedTotal 7 + pairedTotal 8 + three remaining41) + 352614/10^9))

theorem pulseInteractions :
    (∑ i ∈ range13, interactions i) ≤ pulseCross := by
  rw [regroup,pulseCross,←exactInteractions,←exactInteractions,←exactInteractions]
  have bound : three mixed ≤ (twinAllowance 6 + twinAllowance 7 + twinAllowance 8) + three (fullEarlier keep) := by
    unfold three
    rw [splitInteractions,splitInteractions,splitInteractions]
    have u := Trio.Track.Sibling.twinUpper 6 (by decide) (by decide)
    have v := Trio.Track.Sibling.twinUpper 7 (by decide) (by decide)
    have w := Trio.Track.Sibling.twinUpper 8 (by decide) (by decide)
    linarith only [u,v,w]
  have hk : keep = lawTrim := rfl
  rw [hk] at bound
  exact add_le_add le_rfl (bound.trans (add_le_add le_rfl (Window.Latest.chargeLatest.trans (add_le_add complementAll le_rfl))))
#print axioms pulseInteractions
end
end Short2755.Primary.FullGuard
