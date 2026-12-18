import Alias29ColumnAftermath
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (rel : Mirrors w h sk d r T) (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
variable (g : Game Answer) (aux : View → ℝ≥0∞) (credit : ℝ≥0∞)
def dividend := Stopped.weightOf g aux (lastView w (config g) r T a Q L s pk)
def remainder (b : View) := ∃ v, verifies h pk v ∧ ExceptionAt w h sk d r T g.covered b v

theorem premium (perm : Stopped.permitted (Q-2) L)
    (kg : evalWithAnswerFn h (machinePrograms candidate .keygen sk) = some pk)
    (mirror : Mirrors w h sk (config g) r T) (paid : ∀ m, 1 ≤ usedAt h sk m)
    (le : credit ≤ 1)
    (fix : let b := lastView w (config g) r T a Q L s pk
           remainder w h sk (config g) r T pk g b → credit ≤ aux {b with otherBad := false}) :
    ind (succeeds a sk Q h w.coins) * credit ≤ dividend w r T a Q L s pk g aux := by
  by_cases z : succeeds a sk Q h w.coins
  · rw [ind_of z,one_mul]
    have win := played w h sk (config g) r T mirror paid a Q L s pk perm kg z
    have e := disjoin w h sk (config g) r T pk g _ win
    unfold dividend Stopped.weightOf
    split
    · exact le
    next no => exact fix (e.resolve_left no)
  rw [ind_of_not z,zero_mul]
  exact bot_le
#print axioms premium
end
end Short2755.Primary.RootGame.Alias29.External.Projection
