import Uniform2753Families
namespace Uniform2753.Bridge.Tree.Source
open Alias29.Shortage (Ans)
open Alias29.SearchCost Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {D : Finset Query} {A : Type} [Fintype A] {i : Fin 3}

structure Param (i : Fin 3) where
  e : Uniform2753.Fold.Row.Ranking i.succ
  carry : Fin (newCT (i.val+1))

variable (s : Source (layout i) (offers (i.val+1)))
def fault (p : Param i) (v : s.J ⊕ s.A → Ans) : Prop :=
  let xs := s.xs (fun j => v (.inl j))
  let ranks := Uniform2753.Fold.Row.makeRanks i.succ p.e p.carry.val p.carry.isLt
  ¬ valid (offers (i.val+1)) xs ∨
    lost (good ranks) (Uniform2753.Bridge.raw ranks) (fun k => v (.inr k)) xs 14

def fromFamily (p : Family D A (s.J ⊕ s.A) (Param i)) (a : A) :
    PlacementData s (p.failures (fault s)) a where
  pick := p.row a
  e x := (p.param x a).e
  carry x := (p.param x a).carry.val
  fits x := (p.param x a).carry.isLt
  keep x v b h := (p.other _ a x v b h).mp
  misses x v bad ready := by
    have h := (p.own (fault s) a x v).mp bad
    exact h.resolve_left (not_not.mpr ready)

def familyRow (p : Family D A (s.J ⊕ s.A) (Param i)) (a : A) :
    PhysicalRow (p.failures (fault s)) (i.val+1) a :=
  (fromFamily s p a).site.row
#print axioms familyRow
end
end Uniform2753.Bridge.Tree.Source
