import Uniform2754LightScreenPickLeft
import Uniform2754LightScreenPlain

/-! UNTESTED. The root pick of the actual search is the same at the filled table.

The root placement of the factory is `placement (Tree.projected plan) roots stable`, whose pick is `address tree x = repeatQ 1 (table x (repeatQ 0 (table x (merge (pair tree x)))))`, constant on the
one index. Let `u` be the left install of the filled table and `t'` the left install of the table. The left picks are the same (`left_pick_fill`), so `u` and `t'` agree at every address that is not
salt-tagged (`install_congr`, `fill_off`), hence `table u` and `table t'` agree at every query with low bits not two (`table_install_fill`). The tree is a map of `Tree.root sk`, which makes only plain queries
(`root_plain` of `ScreenPlain`), so `pair` is the same; `merge` and `repeatQ` are plain too, so the two table reads agree, and the address is the same (`root_pick_install_fill`). With `ScreenPickLeft` this
removes both pick premises of `ScreenKgFill`: `keygen_liveHash_refreshed_actual`, `kg_liveHash_refreshed_actual`. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

variable {D : Finset Query}

/-- UNTESTED. The left install of the filled table agrees with the left install of the table off the salt-tagged queries. -/
theorem table_install_fill (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (sk : SecretKey) (t : D → Ans) (r : Starts) (v : Sites → Ans) (q : Query) (hq : qLow q ≠ 2) :
    table (((search (factory sites roots cb)).order.left sk).install (Salted.fill ok sk t r) v) q =
      table (((search (factory sites roots cb)).order.left sk).install t v) q := by
  by_cases hD : q ∈ D
  · rw [on_table _ q hD, on_table _ q hD]
    exact install_congr _ t (Salted.fill ok sk t r) v ⟨q,hD⟩ (left_pick_fill sites roots cb ok sk t r)
      (Salted.fill_off ok sk t r ⟨q,hD⟩ (fun m e => ne_secret_of_qLow hq sk m (congrArg Subtype.val e)))
  · unfold table extend
    rw [dif_neg hD, dif_neg hD]

/-- UNTESTED. The root picks of the actual search are the same at the left install of the filled table. -/
theorem root_pick_install_fill (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (sk : SecretKey) (t : D → Ans) (r : Starts) (v : Sites → Ans) :
    ((search (factory sites roots cb)).order.root sk).pick
        (((search (factory sites roots cb)).order.left sk).install (Salted.fill ok sk t r) v) =
      ((search (factory sites roots cb)).order.root sk).pick
        (((search (factory sites roots cb)).order.left sk).install t v) := by
  have hT := table_install_fill sites roots cb ok sk t r v
  have hpair : Final.pair (Tree.projected (Tree.plan sk (cb sk)))
        (((search (factory sites roots cb)).order.left sk).install (Salted.fill ok sk t r) v) =
      Final.pair (Tree.projected (Tree.plan sk (cb sk)))
        (((search (factory sites roots cb)).order.left sk).install t v) := by
    unfold Final.pair
    rw [pathIn_eval (table (((search (factory sites roots cb)).order.left sk).install t v))
      (table (((search (factory sites roots cb)).order.left sk).install (Salted.fill ok sk t r) v)) Plain
      (fun q hq => hT q (qLow_ne_two_of_plain hq.2)) _
      (by unfold Tree.projected; exact pathIn_map _ _ _ _ (root_plain _ sk))]
  apply Function.Embedding.ext
  intro _
  apply Subtype.ext
  change Final.address (Tree.projected (Tree.plan sk (cb sk)))
      (((search (factory sites roots cb)).order.left sk).install (Salted.fill ok sk t r) v) =
    Final.address (Tree.projected (Tree.plan sk (cb sk)))
      (((search (factory sites roots cb)).order.left sk).install t v)
  unfold Final.address
  rw [hpair, hT _ (qLow_ne_two_of_plain (merge_plain _).2), hT _ (qLow_ne_two_of_plain (repeatQ_plain _ _).2)]

/-- UNTESTED. The machine key generation has the same value under the live hash of the original and of the refreshed key; no premise on the picks. -/
theorem keygen_liveHash_refreshed_actual (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) =
      evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) :=
  keygen_liveHash_refreshed_left sites roots cb ok x r fib T v y sk
    (root_pick_install_fill sites roots cb ok x.1.1 x.1.2 r v)

/-- UNTESTED. One public key for the original and the refreshed key, with no premise left on the picks. -/
theorem kg_liveHash_refreshed_actual (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey)
    (pk : PublicKey)
    (kg : evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) = some pk) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) = some pk :=
  (keygen_liveHash_refreshed_actual sites roots cb ok x r fib T v y sk).trans kg

#print axioms root_pick_install_fill
#print axioms keygen_liveHash_refreshed_actual
#print axioms kg_liveHash_refreshed_actual
end
end Alias29.Shortage.Replay
