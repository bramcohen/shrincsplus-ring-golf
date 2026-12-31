import Uniform2754Suffix
import Alias29CheckedStage

namespace Alias29.Integer.Recover

/-- A checked legacy stage can discharge any subtree at the common dates.
    A missing cache key only changes the amount of reduction required. -/
theorem prefixTest {q d : Nat} {a : Nat → Nat}
    (ha : a = phase 16 q d) (s : CheckedStage q d) (hd : d ≤ 3) {t : Tree}
    (h : Tree.test s.c t = true) : Tree.test a t = true := by
  have e : a = s.c := ha.trans ((lastThree 16 q d hd).trans s.C.symm)
  rw [e]
  exact h

theorem routeTest {q d : Nat} {a : Nat → Nat}
    (ha : a = phase 16 q d) (s : CheckedStage q d) (hd : d ≤ 3) {t : Tree}
    (h : Tree.test (fun k => if k < 2^(23-d) then s.c k else a k) t = true) :
    Tree.test a t = true := by
  have e : s.c = a := ((ha.trans (lastThree 16 q d hd)).trans s.C.symm).symm
  simpa only [e, ite_self] using h

#print axioms routeTest

theorem children (f : Nat → Nat) (t : Tree)
    (h : Tree.test f t = true) :
    Tree.test f t.left = true ∧ Tree.test f t.right = true := by
  cases t with
  | leaf k v => exact ⟨h, h⟩
  | split p a b =>
    simp only [Tree.test, Bool.and_eq_true] at h
    exact h

theorem four (f : Nat → Nat) (t : Tree)
    (a : Tree.test f t.left.left = true)
    (b : Tree.test f t.left.right = true)
    (c : Tree.test f t.right.left = true)
    (d : Tree.test f t.right.right = true) :
    Tree.test f t = true :=
  Tree.join f t (Tree.join f t.left a b) (Tree.join f t.right c d)

theorem quarters {f : Nat → Nat} {t : Tree} (h : Tree.test f t = true) :
    (Tree.test f t.left.left = true ∧ Tree.test f t.left.right = true) ∧
    (Tree.test f t.right.left = true ∧ Tree.test f t.right.right = true) :=
  ⟨children f t.left (children f t h).1, children f t.right (children f t h).2⟩

#print axioms four
#print axioms quarters
#print axioms prefixTest
#print axioms children
end Alias29.Integer.Recover
