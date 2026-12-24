import Uniform2754LightScreenTree
import Uniform2754LightScreenPkRoot
import Uniform2754LightScreenKg
import Alias29SrVerified

/-! UNTESTED. The actual key generation is the same under the merged table as under `G`.

`keygenPhysical` says that the machine key generation returns the value of the ideal plan `Pk.kgPlan (publicTree sk)` under every answer function. The ideal plan makes only unframed queries:
`publicTree sk` is a map of the root (`root_unframed` of `ScreenTree`) and `kgPlan_unframed` of `ScreenPkRoot` covers the rest. By `pathIn_eval` the ideal plan has the same value under `mergeH G fib T`
as under `G`, so the machine key generation does too (`keygen_mergeH_actual`), with no premise on the key. This is the `kg` field of `LocalTest` for the physical environment, from the facts of the key
generation only. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Images.Tree _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. The output of the machine key generation program is the output of the run. -/
theorem eval_machinePrograms_keygen (o : Hash) (sk : SecretKey) :
    evalWithAnswerFn o (machinePrograms candidate .keygen sk) =
      (evalWithAnswerFn o (candidate.run .keygen sk)).output := by
  unfold machinePrograms
  rw [evalWithAnswerFn_map]

/-- UNTESTED. The ideal plan of the key generation is unframed. -/
theorem kgPlan_publicTree_unframed (G : Hash) (sk : SecretKey) :
    PathIn G (fun q => frame q = none) (Pk.kgPlan (publicTree sk)) :=
  kgPlan_unframed G _ (by unfold publicTree; exact pathIn_map G _ _ _ (root_unframed G sk))

/-- UNTESTED. The machine key generation has the same value under the merged table as under `G`. -/
theorem keygen_mergeH_actual (G : Hash) (fib : FibTab) (T : DigTab) (sk : SecretKey) :
    evalWithAnswerFn (mergeH G fib T) (machinePrograms candidate .keygen sk) =
      evalWithAnswerFn G (machinePrograms candidate .keygen sk) := by
  rw [eval_machinePrograms_keygen, eval_machinePrograms_keygen,
    (keygenPhysical sk (mergeH G fib T)).1, (keygenPhysical sk G).1,
    pathIn_eval G (mergeH G fib T) _ (fun q hq => otherReply G fib T q hq) _
      (kgPlan_publicTree_unframed G sk)]

/-- UNTESTED. The `kg` premise of the local test for the physical environment. -/
theorem kg_mergeH_actual (G : Hash) (fib : FibTab) (T : DigTab) (sk : SecretKey) (pk : PublicKey)
    (kg : evalWithAnswerFn G (machinePrograms candidate .keygen sk) = some pk) :
    evalWithAnswerFn (mergeH G fib T) (machinePrograms candidate .keygen sk) = some pk :=
  (keygen_mergeH_actual G fib T sk).trans kg

#print axioms eval_machinePrograms_keygen
#print axioms kgPlan_publicTree_unframed
#print axioms keygen_mergeH_actual
#print axioms kg_mergeH_actual
end
end Short2755.Primary.RootGame.Alias29.External.Projection
