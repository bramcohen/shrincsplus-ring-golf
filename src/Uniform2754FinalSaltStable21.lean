import Alias29ColumnFamilyExactCut
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Replay.Salted
open scoped Classical
open scoped Classical
variable {D : Finset Query} {A : Type} {l : Nat} [Fintype A]
    {g : Layout A l} (s : Source D g) (cap : OpenSpace D)
    (x y : D → Ans) (same : ∀ d : D, qLow d.val ≠ 2 → y d = x d)
include same
theorem selected_same (test : Cut) :
    selected test (s.build cap) y = selected test (s.build cap) x := by
  have ag : Agrees l y x := fun d _ h => same d h
  have hc : ∀ a, (s.build cap).checks a y = (s.build cap).checks a x :=
    fun a => s.hold a _ _ ag
  have hr : ∀ a, (s.build cap).read y a = (s.build cap).read x a := by
    intro a
    funext j
    change y (s.draw cap a y j) = x (s.draw cap a x j)
    rw [s.constant cap a y x ag]
    exact same _ (excluded (s.within cap a x j))
  ext a
  simp only [selected,Finset.mem_filter,Layer.mem,Layer.misses,hc,hr]

theorem fails_same (test : Cut) (sk : SecretKey) :
    fails test cap (sk,y) = fails test cap (sk,x) := by
  simp only [fails,Fts.layers,make,selected_same _ cap x y same]
omit same in
theorem fails_install (test : Cut) (sk : SecretKey) {J : Type} (p : Placement D J)
    (tag : ∀ j, qLow (p.pick x j).val = 2) (v : J → Ans) :
    fails test cap (sk,p.install x v) = fails test cap (sk,x) := by
  apply fails_same cap x _ _ test sk
  intro d hd
  apply dif_neg
  rintro ⟨j,rfl⟩
  exact hd (tag j)
#print axioms fails_install
end
end Alias29.Shortage.Keys.Family
