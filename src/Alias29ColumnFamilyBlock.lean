import Alias29ColumnFamilyLocate
import Alias29ColumnForest
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

def depth (i : Nat) := Cycles.h i + 1
def joined : Shp → Bool
  | tip _ => false
  | join _ _ _ _ => true
theorem valid {i : Nat} (hi : i < 7) (nt : i ≠ 3) :
    depth i ≤ 10 ∧ Fits (decide (layer i = 0)) (tr i) (depth i) 0 = true ∧ joined (tr i) = true := by
  interval_cases i <;> first | contradiction | decide +kernel
def nodes : ∀ s : Shp, Inp Node s → Node × Node
  | tip _,_ => (0,0)
  | join _ _ _ _,p => p
theorem nodes_inj (s : Shp) (h : joined s = true) : Function.Injective (nodes s) := by
  cases s with
  | tip r => contradiction
  | join b n x y => exact fun _ _ e => e

def addr (l pos i : Nat) (v : Leaves) : Block i → Query :=
  Sum.elim (fun j => (internal l pos (below v (tr i) (depth i) 0 j)).query)
    (fun j => (terminal l pos (nodes (tr i) j).1 (nodes (tr i) j).2).query)

variable {l pos pos' i : ℕ} (hl : l ≤ 3) (hp : pos < 2^40) (hr : pos' < 2^40)
    {s t : Site} (hs : s.ok (decide (l = 0))) (ht : t.ok (decide (l = 0)))
include hl hp hs in
theorem internal_region : region l (internal l pos s).query := by
  refine ⟨rfl,Or.inl ?_⟩
  rw [Location.low (inside hl hp hs)]
  by_cases h : l = 0
  · subst l; simp only [internal,ite_true];split <;> simp only <;> decide
  · simp only [internal, if_neg h]

include hl hp hs hr in
theorem cross (a b : Node) : (internal l pos s).query ≠ (terminal l pos' a b).query := by
  intro e
  have k := Location.low (inside hl hp hs)
  rw [e] at k
  have z := Offer.low (root_valid hl hr a b)
  rw [k] at z
  unfold internal terminal at z
  split at z
  · split at z <;> simp only at z <;> omega
  · simp only at z;omega
#print axioms valid
end
end Alias29.Shortage.Keys.Family
