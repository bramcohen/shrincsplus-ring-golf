import Uniform2754LightScreenLeftTag
import Alias29ColumnRoot

/-! UNTESTED. The root placement picks are not salt-tagged.

The pick of `Final.placement` is `address tree x = Pk.repeatQ 1 (...)`, a repeat query, which is plain by `plainRepeat` of `SaltClean`; so its low bits are not two for every table `x` and every
tree (`root_pick_plain`). This is the premise `hr` of `liveHash_refreshed_salt` for any root placement of that form. That the root placement of the actual order is `Final.placement`
for the actual tree is not shown here. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open scoped Classical ENNReal
noncomputable section

/-- UNTESTED. Every pick of the root placement is a plain query. -/
theorem root_pick_plain {D : Finset Query} (tree : OracleComp HashSpec Pk.Top) (inc : book ⊆ D)
    (st : Stable tree D) (t : D → Ans) (j : Unit) :
    qLow (((Final.placement tree inc st).pick t j).val) ≠ 2 :=
  qLow_ne_two_of_plain (Salted.plainRepeat _ 1 le_rfl)

#print axioms root_pick_plain
end
end Alias29.Shortage.Replay
