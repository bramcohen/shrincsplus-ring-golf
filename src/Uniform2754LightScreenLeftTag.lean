import Uniform2754LightScreenSaltRead
import Alias29ColumnSaltClean
import Alias29ColumnFactory

/-! UNTESTED. The picks of the left placement are not salt-tagged.

`saltFrame q = none` is exactly `qLow q <> 2` (`qLow_ne_two_of_plain`). Every address picked by `physical inc v` is a site query inside `siteBook` (`Site.inside`), which is plain by `outBook` of
`SaltClean` (`physical_pick_plain`). The left placement of a branch `Slice.left p h` picks `p.pick x` at an index (`left_pick_eq`), so it is plain as soon as the picks of `p` are
(`left_pick_plain`), which gives the premise `hl` of `liveHash_refreshed_salt` for any table. What is not shown: that the placement `p` inside `make`/`prepared` for the actual schedule has
picks of the form `physical`, which needs the unfolding of `make`. The root placement premise `hr` is the next task. -/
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
set_option maxHeartbeats 400000
set_option maxRecDepth 7200
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame

/-- UNTESTED. A plain query has low bits different from two. -/
theorem qLow_ne_two_of_plain {q : Query} (h : Salted.saltFrame q = none) : qLow q ≠ 2 := by
  intro e
  unfold Salted.saltFrame at h
  rw [if_pos e] at h
  cases h

/-- UNTESTED. Every pick of the physical placement is a plain query. -/
theorem physical_pick_plain {D : Finset Query} (inc : siteBook ⊆ D) (v : Lower D) (t : D → Ans) (j : TopSites) :
    qLow (((physical inc v).pick t j).val) ≠ 2 :=
  qLow_ne_two_of_plain (Salted.outBook (Site.inside (addressOK (v.leaves t) j)))

/-- UNTESTED. The left placement of a branch is a pick of the branch placement. -/
theorem left_pick_plain {D : Type} [DecidableEq D] {l r : Shp} (p : Placement D (Branch l r)) (h : Spacious l)
    (P : D → Prop) (hp : ∀ x j, P (p.pick x j)) (x : D → Ans) (j : Sites) :
    P (((Slice.left p h).pick x) j) :=
  hp x _

#print axioms qLow_ne_two_of_plain
#print axioms physical_pick_plain
#print axioms left_pick_plain
end
end Alias29.Shortage.Replay
