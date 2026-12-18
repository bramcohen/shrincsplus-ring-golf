import Alias29ColumnFamilySource
import Alias29ColumnHiddenPool
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Short2755.Primary.RootGame.FitsCert
open Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Replay.Salted
variable {D : Finset Query} {A : Type} {l : Nat} {g : Layout A l} (s : Source D g)
  (cap : OpenSpace D) (ok : Contains D)
theorem excluded {q : Query} (h : region l q) : qLow q ≠ 2 := by
  rcases h.2 with u|u
  · split at u <;> omega
  · omega
theorem goodSalt (sk : SecretKey) (x : D → Ans) (t : Starts) : Agrees l (fill ok sk x t) x :=
  fun d _ e => away ok sk x t d e
theorem read_refresh (sk : SecretKey) (x : D → Ans) (t : Starts) (a : A) :
    (s.build cap).read (fill ok sk x t) a = (s.build cap).read x a := by
  funext j
  change fill ok sk x t (s.draw cap a (fill ok sk x t) j) = x (s.draw cap a x j)
  rw [s.constant cap a _ x (goodSalt ok sk x t)]
  exact away ok sk x t _ (excluded (s.within cap a x j))
theorem bad_refresh [Fintype A] (sk : SecretKey) (x : D → Ans) (t : Starts) :
    (s.build cap).bad (fill ok sk x t) = (s.build cap).bad x := by
  ext a
  have h : (s.build cap).checks a (fill ok sk x t) = (s.build cap).checks a x :=
    s.hold a _ _ (goodSalt ok sk x t)
  rw [Layer.mem,Layer.mem,Layer.misses,Layer.misses,h,read_refresh]

structure Data (D : Finset Query) where
  leaves : BitVec 128 → Source D l0
  branches : BitVec 128 → Source D l1
  tails : BitVec 128 → Source D l2
  roots : BitVec 128 → Source D l3
variable (d : Data D)
def make : Layers D where
  leaf sk := (d.leaves (Tree.seed128 sk)).build cap
  branch sk := (d.branches (Tree.seed128 sk)).build cap
  suffix sk := (d.tails (Tree.seed128 sk)).build cap
  top sk := (d.roots (Tree.seed128 sk)).build cap
theorem fixedPrivate (sk : SecretKey) (x : D → Ans) (p : Private) :
    (make cap d).events (replaceLow sk p,x) = (make cap d).events (sk,x) := by
  simp only [Layers.events,make,high_new]
theorem fixedSalt (sk : SecretKey) (x : D → Ans) (t : Starts) :
    (make cap d).events (sk,fill ok sk x t) = (make cap d).events (sk,x) := by
  simp only [Layers.events,make,bad_refresh]
#print axioms fixedSalt
#print axioms fixedPrivate
end
end Alias29.Shortage.Keys.Family
