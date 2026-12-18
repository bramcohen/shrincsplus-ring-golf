import FlowCanonical
import FlowFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Focus
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

variable (scale : ℕ) (hs : 0 < scale)
def regularTable : Tables := fun i b =>
  Block.Flow.canonical scale hs (load i) b (Block.pulseKernel (load i) b) (Both.curve i)
def twinTable : Tables := fun i b =>
  Block.Flow.canonical scale hs (load i) b (Sibling.pulseKernel (load i) b) (Sibling.lastCurve i)

theorem regularValid (i : Fin 31) : validRow i (regularTable scale hs) :=
  fun b => Block.Flow.fitsCanonical scale hs (load i) b (Block.pulseKernel (load i) b) (Both.curve i)
theorem twinValid (i : Fin 31) : validSiblings i (twinTable scale hs) :=
  fun b => Block.Flow.fitsCanonical scale hs (load i) b (Sibling.pulseKernel (load i) b) (Sibling.lastCurve i)

def directG := quotedG (regularTable scale hs) (twinTable scale hs)

theorem directLedger (z : Row → ℚ) : ledger edgeAmount ceiling z ≤ directG scale hs z :=
  quoteLedger _ _ z (fun i _ => regularValid scale hs i)
    (twinValid scale hs 6) (twinValid scale hs 7) (twinValid scale hs 8)

theorem directFinish
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (hp : directG scale hs z ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  exact edgeFinish q lo hi p z pos hz hm ((directLedger scale hs z).trans hp) game

theorem directFallback
    (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : directG scale hs z ≤ Focus.pool)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (targetRate/2^127) := by
  exact edgeFallback q lo hi p z pos hz hm out ((directLedger scale hs z).trans hp) game
#print axioms directFinish
#print axioms directFallback
end
end Short2755.Primary.RootGame.CellChoice
