import Alias29ColumnFamilyBlock
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Short2755.Primary.RootGame.FitsCert
structure Layout (A : Type) (l : Nat) where
  level : l ≤ 3
  pos : A → Nat
  profile : A → Nat
  unique : Function.Injective pos
  limit : ∀ a, pos a < 2^40
  hi : ∀ a, profile a < 7
  nt : ∀ a, profile a ≠ 3
  he : ∀ a, layer (profile a) = l

def tailID (t : Tail) := t.1.val + 512*t.2.val
def branchID (b : Branch) := b.1.val + 1024*tailID b.2
def ftsID (p : P) := p.1.val + 512*branchID p.2
theorem tail_inj : Function.Injective tailID := by
  intro a b e
  unfold tailID at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem branch_inj : Function.Injective branchID := by
  intro a b e
  unfold branchID at e
  exact Prod.ext (Fin.ext (by omega)) (tail_inj (by omega))
theorem fts_inj : Function.Injective ftsID := by
  intro a b e
  unfold ftsID at e
  exact Prod.ext (Fin.ext (by omega)) (branch_inj (by omega))
def l0 : Layout P 0 where
  level := by decide
  pos := ftsID
  profile p := 4 + (cls p).val
  unique := fts_inj
  limit p := by unfold ftsID branchID tailID;omega
  hi p := by omega
  nt p := by omega
  he p := by unfold layer;rw [if_neg (by omega)]
def l1 : Layout Branch 1 :=
  ⟨by decide,branchID,fun _ => 0,branch_inj,fun b => by unfold branchID tailID;omega,
    fun _ => by decide,fun _ => by decide,fun _ => rfl⟩
def l2 : Layout Tail 2 :=
  ⟨by decide,tailID,fun _ => 1,tail_inj,fun b => by unfold tailID;omega,
    fun _ => by decide,fun _ => by decide,fun _ => rfl⟩
def l3 : Layout (Fin 412) 3 :=
  ⟨by decide,Fin.val,fun _ => 2,fun _ _ e => Fin.ext e,fun b => by omega,
    fun _ => by decide,fun _ => by decide,fun _ => rfl⟩
#print axioms l0
end
end Alias29.Shortage.Keys.Family
