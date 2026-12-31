import Uniform2754Suffix
import Alias29CheckedStage

namespace Alias29.Integer.Recover

/-- A checked legacy stage can discharge any subtree at the common dates.
    A missing cache key only changes the amount of reduction required. -/
theorem prefixTest {q d : Nat} (hd : d ≤ 3) (a : Nat → Nat)
    (ha : a = phase 16 q d) (s : CheckedStage q d) (t : Tree)
    (h : Tree.test s.c t = true) : Tree.test a t = true := by
  have e : a = s.c := ha.trans ((lastThree 16 q d hd).trans s.C.symm)
  rw [e]
  exact h

theorem children (f : Nat → Nat) (t : Tree)
    (h : Tree.test f t = true) :
    Tree.test f t.left = true ∧ Tree.test f t.right = true := by
  cases t with
  | leaf k v => exact ⟨h, h⟩
  | split p a b =>
    simp only [Tree.test, Bool.and_eq_true] at h
    exact h

#print axioms prefixTest
#print axioms children
end Alias29.Integer.Recover
