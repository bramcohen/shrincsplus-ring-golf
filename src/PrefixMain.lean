import PrefixStep
import BuildTrial
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
namespace Prefix
variable {K I : Type} [Fintype K] [Fintype I] {ν : Law K} {bad : K → Bad}
    {w : Row} {q : ℕ}

theorem mainMean (B : CountCert.Process (layout ν bad)) (hw : w ∈ tightTable)
    (π : I → K × Sample P) {μ : Law I} (m : Assemble.scanMarginal B w μ π)
    (other : I → ℚ) (z : ℚ) (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i)
    (c : FactorialCount μ q) (d : Build.Costs μ) (fee saving : ℚ) (hs : 0 ≤ saving)
    (num : both w id + z ≤ RootInactive.room w)
    (pay : both w price + z ≤ fee + saving)
    (high : μ.ev other + saving/2^127 ≤ acc*Cap.U w + Cap.F w) :
    μ.ev (Build.trial (Assemble.pull (score (layout ν bad)) π) z other hz ho c d).tape.mx ≤
      Alt131.c + (cost (target .equal w) .equal - Flex.budget w + fee)/2^127 := by
  have hp : 0 < (layout ν bad).ν.ev (CountCert.Prob B w) := by
    have nn : 0 ≤ (layout ν bad).ν.ev (CountCert.Prob B w) := sum_nonneg fun k _ => mul_nonneg (ν.pos k) (pow_nonneg (B.ok k).1 _)
    apply lt_of_le_of_ne nn
    intro e
    have v := m (fun _ => 1)
    rw [RootGame.const,CountCert.probability,←e] at v
    norm_num at v
  let L := CountCert.updated B w hp
  have pr : Assemble.projects μ (model L w) π :=
    fun f => (m f).trans (CountCert.conditioned B w hp f)
  let x := Assemble.pull (score (layout ν bad)) π
  exact Net.minimal (L:=L) (a:=Build.trial x z other hz ho c d) (x:=x) (other:=other)
    hw hz num rfl rfl (fun j i => nonnegative L j (π i))
    (Assemble.passCounts pr (CountCert.counts L w hw)) (fun _ => min_le_right _ _)
    (Assemble.passFits pr (clipped L w)) fee saving hs pay high
#print axioms mainMean
end Prefix
end
end Short2755.Primary.RootGame.CellChoice
