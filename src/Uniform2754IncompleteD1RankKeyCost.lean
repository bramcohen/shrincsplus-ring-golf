import Uniform2754IncompleteD1RankProject
import Uniform2754IncompleteD1RankCachedCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def zeros (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    if Nat.beq x 0 then 0 else
    Nat.add (zeros d n (x/16)) (if ((x%16) &&& d) == 0 then 1 else 0)

theorem zerosEq (d n x : ℕ) :
    zeros d n x = ((decodeMasks n x).map fun m => m &&& d).count 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    rw [zeros,decodeMasks,if_neg h,List.map_cons,List.count_cons]
    rw [if_neg (by simpa [Nat.beq_eq] using h),ih]
    rfl

theorem maskCostPerm (b : ℕ) {xs ys : List ℕ} (p : xs.Perm ys) :
    maskCost b xs = maskCost b ys := by
  unfold maskCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact (p.map _).prod_eq

def keyCost (b d n x : ℕ) :=
  Nat.mul (wordCount b ^ zeros d n x) (cachedKey b (projectKey d n x))

theorem keyCostEq {b : ℕ} (hb : b ≤ 2) (d n x : ℕ) (hn : n ≤ 8) :
    keyCost b d n x = cachedCost b ((decodeMasks n x).map fun m => m &&& d) := by
  obtain ⟨ms,p,e⟩ := projectKeyEq d n x
  have size := (p.length_eq.trans_le (projectedLength d n x)).trans hn
  have good (a) (h : a ∈ ms) := projectedGood d n x a (p.mem_iff.mp h)
  rw [keyCost,e,cachedKeyEq hb,evalKey,decodeEncode size good,runTotalEq hb,
    rankDataEq b hb _ (fun a h => (good a h).2),zerosEq,cachedCostEq,trimCost b
      ((decodeMasks n x).map fun m => m &&& d)]
  have perm : ms.Perm (trimmed ((decodeMasks n x).map fun m => m &&& d)) :=
    p.trans (List.mergeSort_perm _ _).symm
  rw [maskCostPerm b perm]
  rfl

#print axioms keyCostEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
