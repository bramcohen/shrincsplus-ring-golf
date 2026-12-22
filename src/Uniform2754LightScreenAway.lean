import Alias29ColumnSaltPool

/-! UNTESTED. The filled table equals the table away from the secret addresses.

`fill` is `insertSalts (index ok sk)`, which rewrites exactly the entries at the indices `index ok sk m`. For an address of `D` that is none of them, the filled table equals the table
(`fill_off`, from `reindexOther` over all messages), whatever its tag: this is stronger than `away`, which needs `qLow <> 2`. For a query that is not a secret address `secretAt sk m`, the two
tables agree as hashes, inside or outside `D` (`table_fill_off`). -/
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 3600
variable {D : Finset Query} (ok : Contains D) (sk : SecretKey)

/-- UNTESTED. An address that is no index of a message keeps its entry after the fill. -/
theorem fill_off (x : D → Ans) (t : Starts) (j : D) (h : ∀ m, j ≠ index ok sk m) :
    fill ok sk x t j = x j :=
  reindexOther _ _ x t j (fun m _ => h m)

/-- UNTESTED. A query that is no secret address has the same answer in the filled table and in the table. -/
theorem table_fill_off (x : D → Ans) (t : Starts) (q : Query) (h : ∀ m, q ≠ secretAt sk m) :
    table (fill ok sk x t) q = table x q := by
  by_cases hq : q ∈ D
  · rw [on_table _ q hq, on_table _ q hq]
    exact fill_off ok sk x t ⟨q,hq⟩ (fun m e => h m (congrArg Subtype.val e))
  · unfold table extend
    rw [dif_neg hq, dif_neg hq]

#print axioms fill_off
#print axioms table_fill_off
end
end Alias29.Shortage.Replay.Salted
