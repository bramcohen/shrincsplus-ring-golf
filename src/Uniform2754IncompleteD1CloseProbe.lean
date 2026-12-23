import Uniform2754IncompleteD1MaskRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem sortUnion {xs ys : List ℕ} (p : xs.Perm ys) : xs.mergeSort = ys.mergeSort := by
  have sorted (ms : List ℕ) : ms.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) ms
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂)
    (sorted xs) (sorted ys)
    ((List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm))

/-- Probes zero and one see only the union, optionally with one new bit.
Probes two through four update old cohorts of size one through three. -/
def probeIndex (k : ℕ) : Check → ℕ
  | .skip => 0
  | .join | .leave => 1
  | .old => if 1 ≤ k ∧ k ≤ 3 then k+1 else 0

def probeRate (date t : ℕ) (last : Bool) (i : ℕ) (m : Marks) :=
  if i = 0 then maskRate date t last 0 .skip m
  else if i = 1 then maskRate date t last 0 .join m
  else maskRate date t last (i-1) .old m

theorem probeBound (k : ℕ) (test : Check) : probeIndex k test < 5 := by
  cases test <;> simp only [probeIndex] <;> first | decide | (split <;> omega)

theorem probeExact (date t : ℕ) (last : Bool) (k : ℕ) (test : Check)
    (m : Marks) (fit : m.active.length ≤ k) :
    maskRate date t last k test m = probeRate date t last (probeIndex k test) m := by
  cases test with
  | skip => rfl
  | join => rfl
  | leave =>
    simp only [probeIndex,probeRate,if_false,if_true,show ¬(1:ℕ) = 0 by decide,maskRateEq,Marks.update]
    apply congrArg (indexedQuote _ _)
    exact sortUnion List.perm_middle
  | old =>
    rw [probeIndex]
    split
    next h => simp [probeRate,show k ≠ 0 by omega]
    next h =>
      by_cases hk : k = 0
      · subst k
        have nil : m.active = [] := List.length_eq_zero_iff.mp (by omega)
        simp [probeRate,maskRateEq,Marks.update,nil]
      have big : k > 3 := by omega
      simp [probeRate,maskRateEq,Marks.update,big]

#print axioms probeExact
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
