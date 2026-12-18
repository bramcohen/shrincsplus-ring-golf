import Alias29HighReplay
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

open CellChoice.Prefix Distinct Census _root_.Alias29
variable {I B : Type} [Fintype I] [Fintype B]
theorem fromDraws {K : Type} [Fintype K]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Digest.Place → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)

    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → Digest.Carry)
    (replay : localLaw.Replay w ν m t.tape.toLaw x carry)
    (hw : w ∈ tightTable)

    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (high : c.pooledCost + 2/10^16 ≤ d/10^6)
    (big : Load.HighLaw c) (y : Digest.Place → I → ℚ)
    (large : big.Replay w ν m carry t.tape.toLaw y)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt y)/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by

  have marginal := localLaw.marginal w ν m t.tape.toLaw x replay

  obtain ⟨u,v⟩ := g.limits w r h ν m t.tape.toLaw x hw marginal hz mean regular
  have b := Load.bundled c w r h hw ν m _ d high
    (big.bill w ν m carry t.tape.toLaw y large other excess)
  exact fromMasks t h low edge x total hd nn
    (g.mixture w ν m t.tape.toLaw x hw marginal) u ν m
    (g.test Load.LocalLaw.clipper) (g.good _ Load.LocalLaw.pos)
    (marginal _ Load.LocalLaw.zero Load.LocalLaw.pos)
    (fun j l hne => (localLaw.binary _ _ _ _ _ replay j l hne).le)
    other z point v b he p pay
#print axioms fromDraws
end
end Short2755.Primary.RootGame.Alias29
