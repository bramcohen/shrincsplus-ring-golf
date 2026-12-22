import Alias29ColumnLocalAvg
import Uniform2754LightScreenChoice

/-! UNTESTED. One coin tape that dominates the averaged win, for a fixed key.

`wonAt` uses one coin tape `w.coins` and one key `sk`, while `diceEV` writes the win probability of the key `sk` as the average over the dice of the indicator of success. The two
averages over the salts and the digest tables (`takeEV`) and over the dice are exchanged (`expectedValue_swap`, a sum exchange for two independent draws), so the average over the dice of
the averaged win is the averaged won-gated credit with the win probability in place of the indicator (`dice_swap`). The single objective `tp -> takeEV (ind (succeeds ... tp) * credit)`
is one function of the tape, chosen before the draws of `r` and `T`, and the finite-support argument of `exists_dice_tape` gives one tape in the support whose averaged win is at least that
(`coin_dominates`); `coin_dominates_env` states it for any environment whose coins are that tape. The credit enters only through the fixed function `credit r T` and the hash
function `G r T` stays explicit. The key `sk` is fixed first: the support of the dice depends on it (through the coin bound of `whole a sk`), so for another key the tape is another one;
nothing is claimed for a tape that serves several keys, nor for the key held fixed along the lower plan. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
open Stopped Windows RateAudit Experiment

/-- UNTESTED. Two independent averages can be exchanged. -/
theorem expectedValue_swap {alpha beta : Type} (p : ProbComp alpha) (q : ProbComp beta)
    (f : alpha → beta → ℝ≥0∞) :
    expectedValue p (fun x => expectedValue q (f x)) =
      expectedValue q (fun y => expectedValue p (fun x => f x y)) := by
  simp only [expectedValue_def,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => mul_left_comm _ _ _

variable (a : Player) (sk : SecretKey) (Q : ℕ) (g : Game Answer) (dec : BitVec 256 → Option Answer)
variable (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)

/-- UNTESTED. The dice average of the averaged win is the averaged win probability times the credit. -/
theorem dice_swap :
    expectedValue (dice a sk) (fun tp => takeEV g dec
        (fun r T => ind (succeeds a sk Q (G r T) tp) * credit r T)) =
      takeEV g dec (fun r T =>
        ENNReal.ofReal (withKey (machinePrograms candidate) a Q sk (G r T) : ℝ) * credit r T) := by
  unfold takeEV
  rw [expectedValue_swap (dice a sk) (saltSupply g)]
  congr 1
  funext r
  rw [expectedValue_swap (dice a sk) (ST dec)]
  congr 1
  funext T
  rw [expectedValue_mul_const,← diceEV]

/-- UNTESTED. Some supported tape has an averaged win at least the averaged win probability, with the credit and the hash function explicit. -/
theorem coin_dominates :
    ∃ tp ∈ support (dice a sk),
      takeEV g dec (fun r T =>
        ENNReal.ofReal (withKey (machinePrograms candidate) a Q sk (G r T) : ℝ) * credit r T) ≤
      takeEV g dec (fun r T => ind (succeeds a sk Q (G r T) tp) * credit r T) := by
  obtain ⟨tp,hs,hle⟩ := exists_dice_tape a sk (fun tp => takeEV g dec
    (fun r T => ind (succeeds a sk Q (G r T) tp) * credit r T))
  exact ⟨tp,hs,by rwa [dice_swap] at hle⟩

/-- UNTESTED. The same for any environment whose coins are that tape, in the form used by `wonAt`. -/
theorem coin_dominates_env {S : Type} :
    ∃ tp ∈ support (dice a sk), ∀ w : Env S, w.coins = tp →
      takeEV g dec (fun r T =>
        ENNReal.ofReal (withKey (machinePrograms candidate) a Q sk (G r T) : ℝ) * credit r T) ≤
      takeEV g dec (Local.wonAt w sk a Q G credit) := by
  obtain ⟨tp,hs,hle⟩ := coin_dominates a sk Q g dec G credit
  refine ⟨tp,hs,fun w hw => ?_⟩
  unfold Local.wonAt
  rw [hw]
  exact hle

#print axioms expectedValue_swap
#print axioms dice_swap
#print axioms coin_dominates
#print axioms coin_dominates_env
end
end Short2755.Primary.RootGame.Alias29.External.Projection
