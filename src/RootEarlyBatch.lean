import RootEarlyMix
import KeyPrior
import TerminalBridge
import RootEarlyBlind
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {D J : Type} [Fintype J] [DecidableEq J]
 (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice)
def step (f : J → Choice → ℚ) := ρ.ev (fun j => umean Choice (f j))
def Gives : Prop :=
 ∀ f : J → Choice → ℚ, (∀ j x, 0 ≤ f j x) →
   expectedValue dist (fun d => ENNReal.ofReal (f (read d).1 (read d).2 : ℝ)) =
    ENNReal.ofReal (step ρ f : ℝ)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
 (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
variable {K : Type} [Fintype K]
end
end Short2755.Primary.RootGame.Counter92
