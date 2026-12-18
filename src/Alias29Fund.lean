import Alias29Moment
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-- The measured Alias29 conditions suffice for every funded window. -/
theorem funded {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : J → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mean : t.tape.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs t.tape.toLaw (lit width x) ≤ (1+1/10^6)*(t.tape.ev (sumAt (lit width x)))^2)
    (other : I → ℚ) (z : ℚ)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : t.tape.ev (bill width x) + z ≤ r*a/10^6)
    (heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  exact fundedHeadroom t w r h low edge
    (window t.tape.toLaw x h total hd nn mean joint t.tape.mx other z point regular heavy) he p pay
#print axioms funded
end
end Short2755.Primary.RootGame.Alias29
