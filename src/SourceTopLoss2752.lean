import Top2752LostBound
import SignLogCapTail2752

/-! SourceLean2752.md, A4 for the installed capped plan. -/
namespace Uniform2752.GiveUp.Phys.LogCapTail
open ShrincsGolf OracleComp OracleComp.EvalDist Alias29.Contest
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 64000

theorem source_top_loss (sk : SecretKey) :
    Pr[fun l => l = true | withRandomOracle (capPlan.lost sk)] ≤ 717 / 2 ^ 142 :=
  Alias29.U2752.LostBound.plan_lost_bound capPlan narrowPair sk (capPlan_model sk)

#print axioms source_top_loss
end Uniform2752.GiveUp.Phys.LogCapTail
