import Alias29ColumnCoins
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.Images _root_.Alias29.Contest
open Experiment
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

theorem sameEV {A : Type} {p q : ProbComp A} (e : 𝒮[p] = 𝒮[q]) (f : A → ℝ≥0∞) :
    expectedValue p f = expectedValue q f := by
  apply expectedValue_congr
  intro x
  rw [←probOutput_evalSPMF,e,probOutput_evalSPMF]

variable (a : Player) (sk : SecretKey)
def whole := count (after (machinePrograms candidate) a sk) 0
def dice := TS (coinBound (whole a sk))
def succeeds (Q : Nat) (h : Hash) (tp : Coins) :=
  wins Q (execute h tp (whole a sk) 0)

theorem diceEV (Q : Nat) (h : Hash) :
    ENNReal.ofReal (withKey (machinePrograms candidate) a Q sk h : ℝ) =
    expectedValue (dice a sk) (fun tp => ind (succeeds a sk Q h tp)) := by
  rw [withKey,(chance_ok _ _).2.2]
  have e := withCoins h _ (whole a sk) 0 (Nat.zero_add _).le
  refine (sameEV e (fun x => ind (wins Q x))).trans ?_
  simp only [expectedValue_bind,expectedValue_pure]
  rfl
#print axioms diceEV
end
end Short2755.Primary.RootGame.Alias29.External.Projection
