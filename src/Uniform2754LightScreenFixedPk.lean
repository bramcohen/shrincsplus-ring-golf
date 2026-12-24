import Uniform2754LightScreenPickRoot

/-! UNTESTED. One public key for every start table and every digest table, at fixed `x`, `v`, `y`.

`keygenPhysical` returns `some (evalWithAnswerFn oracle (Pk.kgPlan (publicTree sk)))` under every oracle, so the machine key generation under the live hash `H` is `some` of the value of the ideal plan under `H`.
The ideal plan is plain along every path (`kgPlan_publicTree_plain`), so that value depends only on `H` at plain queries. At a plain query the live hash of the refreshed key is the live hash of the original
key (`liveHash_off` with the actual pick facts `left_pick_fill` and `root_pick_install_fill`), which is the base table of the patched key (`otherReply`, the query being unframed). So the value is
`pk0 := value of the ideal plan under table (patched x v y)`, independent of `r`, `fib` and `T` (`keygen_fixed_pk`), and no public key of the original key is assumed. The same holds for the original key
(`keygen_fixed_pk_orig`). The result does not involve the zero or failure cases of the signer. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open _root_.Alias29.Digest (Answer)
-- `publicTree` and `keygenPhysical` live in `Alias29.Images.Tree`; without this open `publicTree`
-- was an auto-bound implicit and the statements did not elaborate.
open _root_.Alias29.Images.Tree (publicTree keygenPhysical)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query}

/-- UNTESTED. The live hash of the refreshed key is the base table of the patched original key at every plain query. -/
theorem liveHash_refreshed_plain (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (q : Query) (hq : Plain q) :
    liveHash sites roots cb (Salted.refreshed ok x r) fib T v y q =
      table ((search (factory sites roots cb)).patched x.1 v y) q := by
  rw [liveHash_off sites roots cb ok x r fib T v y q (fun m => plain_ne_secret hq x.1.1 m)
    (left_pick_fill sites roots cb ok x.1.1 x.1.2 r) (root_pick_install_fill sites roots cb ok x.1.1 x.1.2 r v) hq.1]
  unfold liveHash
  exact otherReply _ fib T q hq.1

/-- UNTESTED. One public key for every start table and digest table, for the refreshed key, with no assumption on the original key's public key. -/
theorem keygen_fixed_pk (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) =
      some (evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v y)) (Pk.kgPlan (publicTree sk))) := by
  rw [eval_machinePrograms_keygen, (keygenPhysical sk (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y)).1]
  exact congrArg some (pathIn_eval (table ((search (factory sites roots cb)).patched x.1 v y))
    (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) Plain
    (fun q hq => liveHash_refreshed_plain sites roots cb ok x r fib T v y q hq) _
    (kgPlan_publicTree_plain _ sk))

/-- UNTESTED. The same for the original key. -/
theorem keygen_fixed_pk_orig (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (x : Snapshot D) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey) :
    evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) =
      some (evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v y)) (Pk.kgPlan (publicTree sk))) := by
  rw [eval_machinePrograms_keygen, (keygenPhysical sk (liveHash sites roots cb x fib T v y)).1]
  refine congrArg some (pathIn_eval (table ((search (factory sites roots cb)).patched x.1 v y))
    (liveHash sites roots cb x fib T v y) Plain ?_ _ (kgPlan_publicTree_plain _ sk))
  intro q hq
  unfold liveHash
  exact otherReply _ fib T q hq.1

#print axioms liveHash_refreshed_plain
#print axioms keygen_fixed_pk
#print axioms keygen_fixed_pk_orig
end
end Alias29.Shortage.Replay
