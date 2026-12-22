import Alias29ColumnReply

/-! UNTESTED. The key generation under the merged table needs agreement only on the queries it makes.

`PathIn h S p` says that every query made along the answer path of `p` under `h` satisfies `S`. Two answer functions that agree on `S` give the same result along such a path
(`pathIn_eval`, the same induction as `clean_eval` for the book of the table, with the set of queries as a parameter). For the merged table `mergeH G fib T` the answer differs from `G`
exactly on the framed queries (`otherReply`, `rawReply`), so the only agreement needed for `LocalTest.kg` is that the path of the machine key generation under `G` meets no framed query
(`kg_mergeH`); nothing is assumed on queries the key generation does not make, and not on all queries. Whether the path of the actual key generation is unframed, for the supported
tapes, is not shown here; the existing `clean` for the book is the same statement with a different set. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. Every query on the answer path of `p` under `h` lies in `S`. -/
def PathIn {A : Type} (h : Hash) (S : Query → Prop) (p : OracleComp HashSpec A) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => S q ∧ next (h q)) p

/-- UNTESTED. Answer functions that agree on the set of queries of the path give the same result. -/
theorem pathIn_eval {A : Type} (h h' : Hash) (S : Query → Prop) (e : ∀ q, S q → h' q = h q)
    (p : OracleComp HashSpec A) (hp : PathIn h S p) :
    evalWithAnswerFn h' p = evalWithAnswerFn h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change S q ∧ PathIn h S (k (h q)) at hp
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind]
    change evalWithAnswerFn h' (k (h' q)) = evalWithAnswerFn h (k (h q))
    rw [e q hp.1]
    exact ih _ hp.2

/-- UNTESTED. The key generation under the merged table gives the same key as under `G`, when its path under `G` meets no framed query. -/
theorem kg_mergeH (G : Hash) (fib : FibTab) (T : DigTab) (sk : SecretKey) (pk : PublicKey)
    (kg : evalWithAnswerFn G (machinePrograms candidate .keygen sk) = some pk)
    (unframed : PathIn G (fun q => frame q = none) (machinePrograms candidate .keygen sk)) :
    evalWithAnswerFn (mergeH G fib T) (machinePrograms candidate .keygen sk) = some pk :=
  (pathIn_eval G (mergeH G fib T) _ (fun q hq => otherReply G fib T q hq) _ unframed).trans kg

#print axioms pathIn_eval
#print axioms kg_mergeH
end
end Short2755.Primary.RootGame.Alias29.External.Projection
