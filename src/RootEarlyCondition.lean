import RootEarlyMix
import KeyActual
import TerminalBridge
namespace Short2755.Primary.RootGame
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem lawExt {I : Type} [Fintype I] {μ ν : Law I} (h : ∀ i, μ.wt i = ν.wt i) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

namespace AllRows.KeyPrior
variable {K : Type} [Fintype K] (ν : Law K) (F : K → Frozen)
    (hp : 0 < ν.ev (gate F)) (w : Row)
    {J : State K w → Type} [∀ i, Fintype (J i)] (kernel : ∀ i, Law (J i))

theorem rawProject :
    Assemble.projects (jointLaw (prior ν (Draws w)) kernel) (prior ν (Draws w)) Sigma.fst :=
  jointLaw.projects _ _

theorem firstCondition :
    restricted ν F hp (rawProject ν w kernel) =
      jointLaw (prior (accepted ν F hp) (Draws w)) kernel := by
  apply lawExt
  intro z
  simp only [restricted,CountCert.posterior]
  rw [gateMean ν F (rawProject ν w kernel)]
  simp only [jointLaw,prior,Assemble.extend,accepted,CountCert.posterior]
  ring

theorem baseProject : Assemble.projects (prior ν (Draws w)) (prior ν (Draws w)) id :=
  fun _ => rfl

theorem lastCondition :
    successful ν F hp w (rawProject ν w kernel) =
      jointLaw (successful ν F hp w (baseProject ν w)) kernel := by
  apply lawExt
  intro z
  simp only [successful,rawSuccess,CountCert.posterior,
    projects ν F hp (rawProject ν w kernel) (event (frozen ν F hp) w),
    projects ν F hp (baseProject ν w) (event (frozen ν F hp) w)]
  rw [firstCondition]
  simp only [restricted,CountCert.posterior,jointLaw]
  rw [gateMean ν F (baseProject ν w)]
  simp only [prior,Assemble.extend,accepted,CountCert.posterior,id_eq]
  ring

def successfulCount {q : ℕ} (a : ∀ i, FactorialCount (kernel i) q) :
    FactorialCount (successful ν F hp w (rawProject ν w kernel)) q where
  n z := (a z.1).n z.2
  bounded z := (a z.1).bounded z.2
  moments j := by
    rw [lastCondition]
    exact (jointLaw.count _ kernel a).moments j

#print axioms successfulCount
end AllRows.KeyPrior
end
end Short2755.Primary.RootGame
