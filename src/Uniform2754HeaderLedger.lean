import Uniform2754HeaderJoin
import Uniform2754LedgerCore
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry Reentry.Ledger2754
open _root_.Alias29.U2754.Digest
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def adjustedRegular : ℚ := regularCost - (ratio - headerReserve*10^6)
def gain : ℚ := 5193693/10^5

theorem reprice {room : ℚ} (h : Ledger2754.Fits room) :
    adjustedRegular + heavyCost + (room + gain) ≤ cap ∧
    heavyCost ≤ 3200 ∧
    ratio*actualGrid.sumFee Load.linearFee ≤ 40000/10^6 ∧
    ratio*actualGrid.sumFee Load.directFee + headerReserve ≤ adjustedRegular/10^6 ∧
    ratio*(actualHeavy.pooledCost + 2/10^16) ≤ heavyCost/10^6 := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨?_,c,?_,?_,?_⟩
  · unfold adjustedRegular gain cap ratio Uniform2754.scale headerReserve
    linarith only [a]
  · unfold Ledger2754.charge at b
    unfold ratio
    linarith only [b]
  · unfold adjustedRegular regularCost Ledger2754.charge External.reserve ratio
    apply le_of_eq
    ring
  · unfold heavyCost Ledger2754.charge ratio Uniform2754.pad
    linarith

theorem ledgerFunded {I K : Type} [Fintype I] [Fintype K]
    {room : ℚ} (hfit : Ledger2754.Fits room) (ok : 0 ≤ room+gain)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (carry : K → Carry)
    (ordinary : replay actualLaw w ν m t.tape.toLaw x carry)
    (y : Place → I → ℚ)
    (large : highReplay largeLaw w ν m carry t.tape.toLaw y)
    (e : Place → I → ℚ)
    (hdr : ∀ j, t.tape.ev (e j) ≤ ν.ev fun k =>
      batch (Draw2754.conditionalDraw (m k) (carry k)) (readHeader (m k) j)
        (2^40+w.cap) (fun _ => 0) default)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c (sumAt (liftScore x) i / 2^127) +
      (sumAt (liftScore y) i + sumAt e i)/2^127)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  obtain ⟨pool,hd,mean,reg,high⟩ := reprice hfit
  exact joined t h low edge x ((le_add_of_nonneg_right ok).trans pool) hd nn ν m
    actualGrid actualLaw carry ordinary mean reg actualHeavy high largeLaw y large e hdr point he p pay

theorem forecastRoom (r : Prices 2510 3089 1136 86) :
    adjustedRegular + heavyCost + 146027079/10^5 ≤ cap := by
  have h := (reprice (Ledger2754.forecast r)).1
  unfold gain at h
  linarith only [h]
#print axioms reprice
#print axioms ledgerFunded
#print axioms forecastRoom
end
end Short2755.Primary.RootGame.Alias29.Draw2754
