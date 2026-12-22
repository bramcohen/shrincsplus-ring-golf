import Uniform2754IncompleteD1RankFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def maskCost (b : ℕ) (ms : List ℕ) : ℕ :=
  ((List.range (wordCount b)).map fun i =>
    (ms.map fun m => indexedBelow b i m).prod).sum

def trimmed (ms : List ℕ) := (ms.filter (· != 0)).mergeSort

theorem trimProduct (f : ℕ → ℕ) (ms : List ℕ) :
    (ms.map f).prod = f 0 ^ ms.count 0 * ((trimmed ms).map f).prod := by
  have p : (trimmed ms).Perm (ms.filter (· != 0)) := List.mergeSort_perm _ _
  rw [(p.map f).prod_eq]
  clear p
  induction ms with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      simp [ih,pow_succ]
      ac_rfl
    · simp [ha,ih,mul_left_comm]

theorem trimCost (b : ℕ) (ms : List ℕ) :
    maskCost b ms = wordCount b ^ ms.count 0 * maskCost b (trimmed ms) := by
  unfold maskCost
  rw [←List.sum_toFinset _ List.nodup_range,←List.sum_toFinset _ List.nodup_range,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [List.mem_toFinset] at hi
  have eq : indexedBelow b i 0 = wordCount b := by
    rw [indexedBelowEq (List.mem_range.mp hi),below,if_pos rfl]
  simpa only [eq] using trimProduct (indexedBelow b i) ms

#print axioms trimCost
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
