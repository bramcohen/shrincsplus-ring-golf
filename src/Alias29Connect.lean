import Alias29Product
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

open CellChoice.Prefix Distinct Census _root_.Alias29
variable {I B : Type} [Fintype I] [Fintype B]
theorem fromReplay {X K D : Type} [Fintype D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype K]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : S0 X → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)

    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask X)
    (g : Load.Grid B) (localLaw : Load.LocalLaw g D)
    (replay : localLaw.Replay w ν m t.tape.toLaw x)
    (hw : w ∈ tightTable)
    (mean : (g.mixture w ν m t.tape.toLaw x hw (localLaw.marginal _ _ _ _ _ replay)).mean ≤ r*40000/10^6)
    (other : I → ℚ) (z : ℚ)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : (g.mixture w ν m t.tape.toLaw x hw (localLaw.marginal _ _ _ _ _ replay)).forecast + z ≤ r*a/10^6)
    (heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by

  have marginal := localLaw.marginal w ν m t.tape.toLaw x replay
  exact fromMasks t h low edge x total hd nn
    (g.mixture w ν m t.tape.toLaw x hw marginal) mean ν m
    (g.test Load.LocalLaw.clipper) (g.good _ Load.LocalLaw.pos)
    (marginal _ Load.LocalLaw.zero Load.LocalLaw.pos)
    (fun j l hne => (localLaw.binary _ _ _ _ _ replay j l hne).le)
    other z point regular heavy he p pay
#print axioms fromReplay
end
end Short2755.Primary.RootGame.Alias29
