import Uniform2754LightScreenSwap
import Alias29ColumnLocalAvg

/-! UNTESTED. The two cases of the expense, in the form of `Local.wonAt`.

`expenseAt` is `optionPay` of the weight at the recorded entry. With no entry the expense is zero (`expenseAt_none`, definitional: no entry means no billed signature). With an entry `(v,y)` it is
the indicator that the signer, with the fixed key `z.1`, the fixed table answer `h v y` and the coin tape `tp`, succeeds, times the rebate of the fixed loss `loss z v y`
(`expenseAt_some`), which is `Local.wonAt` of any environment whose coins are `tp`, with the constant table map `fun _ _ => h v y` and the constant credit `fun _ _ => rebate (loss z v y)`
(`expenseAt_some_eq_wonAt`). The credit is constant in the starts and the table: it does not depend on the draw `(r,T)` that `wonAt` ranges over. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3600

variable {D : Finset Query} (a : Player) (Q : Nat) (loss : Pay D)

/-- UNTESTED. No recorded entry: the expense is zero. -/
theorem expenseAt_none (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (tp : Coins) :
    expenseAt a Q loss z h none tp = 0 := rfl

/-- UNTESTED. A recorded entry: the indicator of success at the fixed key, table answer and tape, times the fixed rebate. -/
theorem expenseAt_some (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (v : Sites → Ans) (y : Ans) (tp : Coins) :
    expenseAt a Q loss z h (some (v,y)) tp = ind (succeeds a z.1 Q (h v y) tp) * rebate (loss z v y) := rfl

/-- UNTESTED. The same as `Local.wonAt` for any environment with these coins, a constant table map and a constant credit. -/
theorem expenseAt_some_eq_wonAt {S : Type} (w : Env S) (z : Seed D) (h : (Sites → Ans) → Ans → Hash)
    (v : Sites → Ans) (y : Ans) (r : Starts) (T : DigTab) :
    expenseAt a Q loss z h (some (v,y)) w.coins =
      Local.wonAt w z.1 a Q (fun _ _ => h v y) (fun _ _ => rebate (loss z v y)) r T := rfl

#print axioms expenseAt_some_eq_wonAt
end
end Alias29.Shortage.Replay
