import Alias29ColumnFamilyInvariant
import Alias29ColumnFamilyHt
import Alias29ColumnFamilyCheck
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Alias29.Images.FieldTree.Sr
open Short2755.Primary.RootGame.FitsCert
variable {D : Finset Query} {A : Type} {l : Nat} (g : Layout A l) (seed : BitVec 128)

def carry (a : A) (x : D → Ans) :=
  (Ht.nd l (g.pos a/fan l) seed (Final.table x) ((g.pos a%fan l) ^^^ 1)).toNat

def produce (v : A → (D → Ans) → Leaves)
    (h : ∀ a x y, Agrees l x y → v a x = v a y) : Source D g where
  tips := v
  keep := h
  tests a x := test _ _ g.level (g.he a) (carry g seed a x)
  hold a x y u := by
    have eq : carry g seed a x = carry g seed a y :=
      congrArg BitVec.toNat (Ht.stable _ _ (Ht.shared g.level u) _ _)
    rw [eq]
def htTips (a : A) (x : D → Ans) : Leaves :=
  (htCtx (l-1) (g.pos a) ((List.range (Tree.htN (l-1))).map
    (Ht.nd (l-1) (g.pos a) seed (Final.table x)))).lv
def htSource (D : Finset Query) : Source D g := produce g seed (htTips g seed) (by
  intro a x y u
  have eq := funext (Ht.stable (l-1) (g.pos a) (Ht.shared g.level u) seed)
  unfold htTips
  rw [eq])
def sources (v : BitVec 128 → P → (D → Ans) → Leaves)
    (h : ∀ key a x y, Agrees 0 x y → v key a x = v key a y) : Data D :=
  ⟨fun key => produce l0 key (v key) (h key),fun key => htSource l1 key D,
    fun key => htSource l2 key D,fun key => htSource l3 key D⟩
#print axioms sources
end
end Alias29.Shortage.Keys.Family
