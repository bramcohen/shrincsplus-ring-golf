import Uniform2754ChainWarmProofTraceEndWild
import Uniform2754ChainWarmProofTraceFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk
namespace GridInvoice
open Forward.RoundedRates

def bill (D : Books) (C : WarmCore.Cube) : Values := fun i r =>
  match r with
  | .inl s => ∑ d : Fin 4,Send.pay 16 26 (i.val+1) d sharedRaw.expand
      (Send.midPrice D.m) (Send.endPrice C) s
  | .inr l => ∑ d : Fin 4,max 0 (Tight.roughCost sharedRaw.expand (i.val+1) 26 d
      (Send.midPrice D.m) (Send.endPrice C) l)

theorem permitted {D : Books} {C : WarmCore.Cube} (ok : Correct D) (hc : Send.EndOK C)
    (K : WidthPolicy) : Accepted D K (bill D C) := by
  intro i _
  constructor
  · intro s hs
    have good : Sound s (i.val+1) := by
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hs
      exact runValid (quoteTable D) (2^500) (Event.width a) (i.val+1) 26 (2^192) (K i a) 7 s ha
    exact sum_le_sum fun d _ => Send.finalUpper ok.m hc (by omega) d good
  intro l hl
  exact sum_le_sum fun d _ => Send.looseUpper ok.m hc (by omega) d hl

theorem charged [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    {D : Books} {C : WarmCore.Cube} (ok : Correct D) (hc : Send.EndOK C) (K : WidthPolicy) :
    (∑ i : Fin 26,retainedAt i) ≤ charge D K (bill D C) + dutyPrice E + 123/1000 :=
  invoice now due ok (permitted ok hc K)

#print axioms charged
