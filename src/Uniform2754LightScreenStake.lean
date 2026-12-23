import Uniform2754LightScreenBridge
import Uniform2754LightScreenFinite

/-! UNTESTED. The external search bound with the stake as the charged target.

`Ledger.externalSearchBound_target` (ScreenBridge) at the extended keys `extended sites roots cb (sideDraw dec a)`, the seed of the pool key, the plan of the search and the reward
`remaining (machinePrograms candidate) a Q D p.order loss`, with the target `stake sites roots cb dec a Q loss`. Its two side conditions come from the earlier files: the average of the actual
experiment is at most the average stake (`actual_le_stake`) and the average stake is finite (`stake_avg_ne_top`, from `pos` only).

What the charged target needs, against the old premise. Old: `Charged f u adv q n k (actual k - gap k - exceptional k)` for the pointwise experiment payoff `actual k`. New:
`Charged f u adv (Q-2) n k (stake k - gap k - exceptional k)` for the stake of the same key `k = (pool key, fibre table, coins)`, the average over the digest table of the expense of the signing
program, with the same key, fibre table and coin tape. The new premise is about a different, larger quantity: the stake is not the actual payoff at `k`, only its average dominates the average of the actual
payoff. Nothing else is assumed: the ledger index is `Q-2` as in the existing use, while the stake and the reward use `Q` of the game. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)
variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
variable {B : Type} [Fintype B] {g : Short2755.Primary.RootGame.Alias29.Load.Grid B} {c : Short2755.Primary.RootGame.Alias29.Load.Charges}
    {x₀ : Short2755.Primary.RootGame.Alias29.Load.TableLaw g} {y₀ : Short2755.Primary.RootGame.Alias29.Load.HighLaw c} {a₀ d₀ : ℚ}
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]

include pos in
/-- UNTESTED. The external search is at most the ledger bound when the stake, not the actual payoff, is charged. -/
theorem search_le_stake (L : Ledger x₀ y₀ a₀ d₀) (complete : Extends D)
    (f : Snapshot D × Side → Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Failures) (u : Snapshot D × Side → Key)
    (adv : Snapshot D × Side → Adv Salt Msg Answer) (n : ℕ)
    (low : 1 ≤ Q - 2) (hi : Q - 2 ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Laws (extended sites roots cb (sideDraw dec a)) f) (gap exceptional : Snapshot D × Side → ℝ≥0∞)
    (traces : ∀ k, Charged f u adv (Q - 2) n k (stake sites roots cb dec a Q loss k - gap k - exceptional k))
    (rest : expectedValue (extended sites roots cb (sideDraw dec a)) exceptional ≤ ENNReal.ofReal (Short2755.Primary.RootGame.CellChoice.Build.residualBudget:ℝ))
    (small : expectedValue (extended sites roots cb (sideDraw dec a)) gap ≤ ENNReal.ofReal (lossCap (Q - 2):ℝ)) :
    externalSearch (extended sites roots cb (sideDraw dec a)) seed (search (factory sites roots cb)).plan
        (remaining (machinePrograms candidate) a Q D (search (factory sites roots cb)).order loss) ≤
      ENNReal.ofReal (((Q - 2 : ℕ) * (1/2^127) : ℚ) : ℝ) :=
  L.externalSearchBound_target (extended sites roots cb (sideDraw dec a)) f u adv (Q - 2) n seed
    (search (factory sites roots cb)).plan
    (remaining (machinePrograms candidate) a Q D (search (factory sites roots cb)).order loss)
    (remaining_nonneg a Q loss _) low hi hn laws (stake sites roots cb dec a Q loss) gap exceptional
    (stake_avg_ne_top sites roots cb dec a Q loss pos) traces rest small
    (actual_le_stake sites roots cb dec a Q loss pos complete)

#print axioms search_le_stake
end
end Alias29.Shortage.Replay
