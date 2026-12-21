import Uniform2754IncompleteSideKeyMono

namespace Uniform2754.SideEval

/-- A price certificate for each count from two through q. -/
def Menu (m L h q : Nat) := ∀ c : Nat, 2 ≤ c → c ≤ q → Key m L h c

namespace Menu
variable {m L h q r : Nat}

def empty : Menu m L h 1 := fun _ lo hi => False.elim (by omega)

/-- Use a single certificate for every new count above q and at most r. -/
def extend (xs : Menu m L h q) (a : Key m L h r) : Menu m L h r :=
  fun c lo hi => if hc : c ≤ q then xs c lo hc else a.weaken (Nat.le_refl _) hi

def take (xs : Menu m L h q) (le : r ≤ q) : Menu m L h r :=
  fun c lo hi => xs c lo (Nat.le_trans hi le)

theorem old (xs : Menu m L h q) (a : Key m L h r)
    {c : Nat} (lo : 2 ≤ c) (hi : c ≤ r) (le : c ≤ q) :
    xs.extend a c lo hi = xs c lo le := by
  simp [extend, le]

theorem fresh (xs : Menu m L h q) (a : Key m L h r)
    {c : Nat} (lo : 2 ≤ c) (hi : c ≤ r) (lt : q < c) :
    xs.extend a c lo hi = a.weaken (Nat.le_refl _) hi := by
  simp [extend, Nat.not_le_of_lt lt]

#print axioms old
#print axioms fresh
#print axioms take
end Menu
end Uniform2754.SideEval
