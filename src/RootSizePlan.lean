import RootSizeLedger
import RootSizeResidual
import RootActiveCertNumbers
namespace Short2755.Primary.RootSize
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (three)
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def chargeG (i : Fin 31) (x : Hist i → ℚ) := Cells.weight Windows.G i * umean (Hist i) x
theorem separate (i : Fin 31) {J : Type} [Fintype J] (f g : Hist i → J → ℚ)
    (keep : ∀ a, ∑ j, f a j ≤ obs i a) (shrink : ∀ a j, g a j ≤ f a j) :
    Terminal.ActiveCert.cell i price ≤ chargeG i (fun a => diagonal (f a) (g a)) +
      chargeG i (fun a => interaction (g a)) + chargeG i (fun a => obs i a - ∑ j, f a j) := by
  unfold Terminal.ActiveCert.cell chargeG
  rw [←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left (residual (obs i) f g keep shrink le_rfl le_rfl le_rfl) (Cells.nonneg _ _)

-- All price and mean premises here are open. The decimal allocations are sufficient.
theorem plan (z c₆ c₇ c₈ : ℚ)
    (hm : both tightG id + z ≤ RootInactive.room tightG)
    (rest : both tightG price - three price + z ≤ 4000/10^6)
    (p₆ : Terminal.ActiveCert.cell 6 price ≤ 660/10^6 + c₆)
    (p₇ : Terminal.ActiveCert.cell 7 price ≤ 660/10^6 + c₇)
    (p₈ : Terminal.ActiveCert.cell 8 price ≤ 613/10^6 + c₈)
    (extra : c₆ + c₇ + c₈ ≤ 4516/10^6) :
    RootGame.Assemble.direct true tightG z := by
  refine ⟨hm, le_trans ?_ (show 10449/10^6 ≤ RootGame.Gain.limitAt true tightG by decide +kernel)⟩
  unfold three at rest
  linarith only [rest,p₆,p₇,p₈,extra]
#print axioms separate
#print axioms plan
end
end Short2755.Primary.RootSize
