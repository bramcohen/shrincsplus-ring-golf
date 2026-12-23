import AllRowsAt
import RootCountScanAt
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]
variable (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row)

/-! UNTESTED. `AllRows.unconditioned` and `AllRows.mass` with the fuel explicit: the prior over `DrawsAt m w` runs
exactly the count-certificate process `CountCert.scansAt m` at the same fuel. -/

theorem unconditionedAt (m : ℕ) (g : K × Sample P → ℚ) :
    (prior ν (DrawsAt m w)).ev (fun s => eventAt F w m s * g (readoutAt F w m s)) =
    CountCert.run (CountCert.scansAt ν bad F o m) w g := by
  rw [priorEv,CountCert.run]
  apply congrArg ν.ev
  funext k
  refine Eq.trans ?_ (execute (takeOne (F k) m {}) ((CountCert.scansAt ν bad F o m).step k)
    (step (F k) _) (fun r => g (k,r)) _ _ _)
  apply umean_congr
  intro t
  change eventAt F w m (k,t) * g (readoutAt F w m (k,t)) = pay (fun r => g (k,r)) (outcomeAt F w m (k,t))
  unfold eventAt readoutAt
  cases outcomeAt F w m (k,t) <;> simp [pay]

theorem massAt (m : ℕ) :
    (prior ν (DrawsAt m w)).ev (eventAt F w m) = CountCert.run (CountCert.scansAt ν bad F o m) w (fun _ => 1) := by
  simpa only [mul_one] using unconditionedAt ν bad F o w m (fun _ => 1)

#print axioms unconditionedAt
#print axioms massAt
end
end Short2755.Primary.RootGame.AllRows
