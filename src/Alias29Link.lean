import Alias29Conditional
import Alias29Sampler
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

open CellChoice.Prefix Distinct Census _root_.Alias29
variable {I B : Type} [Fintype I] [Fintype B]
theorem fromMasks {X K : Type} [Fintype X] [DecidableEq X] [Fintype K]
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : S0 X → I → ℚ) {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mix : Mixture t.tape.toLaw x B)
    (mean : mix.mean ≤ r*40000/10^6)
    (ν : Law K) (m : K → Mask X) (f : Fin 3 → ℕ → ℚ) (hf : ∀ u, Good (f u))
    (marginal : ∀ j, t.tape.ev (lit width x j) = ν.ev fun k => roll (m k).law
      (fun u => masked tier (fun l => (m l).allowed) f k j (u j)) (2^40+w.cap) (fun _ => 0))
    (binary : ∀ j l, j ≠ l → t.tape.ev (fun i => lit width x j i * lit width x l i) ≤
      ν.ev (fun k => roll (m k).law (fun u =>
        masked tier (fun z => (m z).allowed) f k j (u j) *
        masked tier (fun z => (m z).allowed) f k l (u l)) (2^40+w.cap) (fun _ => 0)))
    (other : I → ℚ) (z : ℚ)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : mix.forecast + z ≤ r*a/10^6)
    (heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have joint := Reweighted.tape t.tape.toLaw ν (lit width x) w hw tier
    (fun k => (m k).allowed) (fun k => (m k).weight) f (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    hf (fun k => (m k).law) (fun k => (m k).exactRate) marginal binary
  exact fromMixture t h low edge x total hd nn mix mean joint other z point regular heavy he p pay
#print axioms fromMasks
end
end Short2755.Primary.RootGame.Alias29
