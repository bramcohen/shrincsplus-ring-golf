import Uniform2754LightScreenKgFill
import Uniform2754LightScreenLeftTag
import Alias29ColumnUntouched

/-! UNTESTED. The picks of the actual left placement are the same at the filled table.

`makeDet` (Untouched) says that the schedule of `make` is determined: its left picks are picks of the underlying placement `p`, and when `p.pick y = p.pick x` and `observe p y = observe p x`
the left picks agree. For the factory, `p = physical sites (layer D sk)`, whose pick reads only `(layer D sk).leaves`. The filled table has the same leaves (`topLeavesSalt`, since the fill changes
only salt-tagged queries, `table_fill_off`), so the physical pick is the same (`physical_fill_pick`), and the observation is the same since every pick is plain (`physical_pick_plain`) and the fill is
the identity away from the secret addresses (`observe_fill`). So `hpl` of `ScreenKgFill` and `ScreenOutside` holds for the actual left placement (`left_pick_fill`). No new premise. The root placement
premise `hpr` is not treated here. -/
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

/-- UNTESTED. A query that is not salt-tagged is no secret address. -/
theorem ne_secret_of_qLow {q : Query} (hq : qLow q ≠ 2) (sk : SecretKey) : ∀ m, q ≠ secretAt sk m :=
  fun m e => hq (e ▸ secretTag sk m)

/-- UNTESTED. The leaves of the layer are the same at the filled table. -/
theorem leaves_fill (ok : Salted.Contains D) (sk : SecretKey) (t : D → Ans) (r : Starts) :
    (layer D sk).leaves (Salted.fill ok sk t r) = (layer D sk).leaves t := by
  change (FieldTree.Sr.htCtx 3 0 (Tree.topLeaves sk (table (Salted.fill ok sk t r)))).lv =
    (FieldTree.Sr.htCtx 3 0 (Tree.topLeaves sk (table t))).lv
  rw [Tree.topLeavesSalt sk (fun q hq => Salted.table_fill_off ok sk t r q (ne_secret_of_qLow hq sk))]

/-- UNTESTED. The physical placement picks the same addresses at the filled table. -/
theorem physical_fill_pick (sites : siteBook ⊆ D) (ok : Salted.Contains D) (sk : SecretKey) (t : D → Ans) (r : Starts) :
    (physical sites (layer D sk)).pick (Salted.fill ok sk t r) = (physical sites (layer D sk)).pick t := by
  change wireAddress sites ((layer D sk).leaves (Salted.fill ok sk t r)) = wireAddress sites ((layer D sk).leaves t)
  rw [leaves_fill]

/-- UNTESTED. The physical placement observes the same values at the filled table. -/
theorem observe_fill (sites : siteBook ⊆ D) (ok : Salted.Contains D) (sk : SecretKey) (t : D → Ans) (r : Starts) :
    observe (physical sites (layer D sk)) (Salted.fill ok sk t r) = observe (physical sites (layer D sk)) t := by
  unfold observe
  rw [physical_fill_pick sites ok sk t r]
  congr 1
  funext j
  apply Salted.fill_off ok sk t r
  intro m e
  have h2 := physical_pick_plain sites (layer D sk) t j
  rw [e] at h2
  exact h2 (secretTag sk m)

/-- UNTESTED. The left picks of the actual search are the same at the filled table. -/
theorem left_pick_fill (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (sk : SecretKey) (t : D → Ans) (r : Starts) :
    ((search (factory sites roots cb)).order.left sk).pick (Salted.fill ok sk t r) =
      ((search (factory sites roots cb)).order.left sk).pick t := by
  have det : Determined (prepared sites sk).toSchedule := makeDet _ _ _ _ _ _
  exact (det.2 t (Salted.fill ok sk t r) (physical_fill_pick sites ok sk t r) (observe_fill sites ok sk t r)).1

/-- UNTESTED. The machine key generation under the live hash of the refreshed key, with the left premise discharged. -/
theorem keygen_liveHash_refreshed_left (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey)
    (hpr : ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install (Salted.fill ok x.1.1 x.1.2 r) v) =
      ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install x.1.2 v)) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) =
      evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) :=
  keygen_liveHash_refreshed sites roots cb ok x r fib T v y sk (left_pick_fill sites roots cb ok x.1.1 x.1.2 r) hpr

#print axioms leaves_fill
#print axioms physical_fill_pick
#print axioms observe_fill
#print axioms left_pick_fill
#print axioms keygen_liveHash_refreshed_left
end
end Alias29.Shortage.Replay
