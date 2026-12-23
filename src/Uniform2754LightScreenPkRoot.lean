import Uniform2754LightScreenUnframed
import Alias29PkExecution

/-! UNTESTED. The last stage of the key generation is unframed.

`Pk.root p` is the pair query `merge p` followed by `repeats`, two queries `repeatQ 0 a` and `repeatQ 1 b`. Each is unframed (`merge_unframed`, `repeatQ_unframed`), so along every answer
path the stage is unframed (`rootStage_unframed`), and `kgPlan tree` is unframed as soon as its tree part is (`kgPlan_unframed`). The tree part, the leaf and search queries, is the open part. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. The repeat stage makes only unframed queries. -/
theorem repeats_unframed (h : Hash) (p : Startup.Node × Startup.Node) (a : BitVec 256) :
    PathIn h (fun q => frame q = none) (Pk.repeats p a) := by
  unfold Pk.repeats
  exact pathIn_bind h _ _ _ ⟨repeatQ_unframed 0 a,trivial⟩
    (pathIn_bind h _ _ _ ⟨repeatQ_unframed 1 _,trivial⟩ (pathIn_pure h _ _))

/-- UNTESTED. The root stage of the key generation makes only unframed queries. -/
theorem rootStage_unframed (h : Hash) (p : Startup.Node × Startup.Node) :
    PathIn h (fun q => frame q = none) (Pk.root p) := by
  unfold Pk.root
  exact pathIn_bind h _ _ _ ⟨merge_unframed p,trivial⟩ (repeats_unframed h p _)

/-- UNTESTED. The key generation plan is unframed when its tree part is. -/
theorem kgPlan_unframed (h : Hash) (tree : OracleComp HashSpec Pk.Top)
    (ht : PathIn h (fun q => frame q = none) tree) :
    PathIn h (fun q => frame q = none) (Pk.kgPlan tree) := by
  unfold Pk.kgPlan
  exact pathIn_bind h _ _ _ ht
    (rootStage_unframed h ((evalWithAnswerFn h tree).getD (0, 0)))

#print axioms rootStage_unframed
#print axioms kgPlan_unframed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
