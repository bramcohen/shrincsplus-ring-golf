import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

The closed-function tree lookup of the q16 pilot (`Forest.tip`, `Forest.fork`, level `k+1` element `j` is
`fork (level k j) (level k (j + half))`, the root index shifted right at each fork).  `level_apply` states that
the lookup of index `i` at level `k` is the leaf value `vals (j + 2^(d-k) * (i % 2^k))`; at the root (`k = d`, `j = 0`)
`root_apply` gives `vals (i % 2^d)`, so the tree is the table `vals` on indices below `2^d`.  The two functions are
copies of the pilot's `tip` and `fork`.  No `sorry`.
-/
namespace Uniform2754.LightTreeLookup

def tip (v _ : Nat) : Nat := v
def fork (l r : Nat → Nat) (i : Nat) : Nat :=
  (cond (Nat.beq (Nat.land i 1) 0) l r) (Nat.shiftRight i 1)

def level (d : Nat) (vals : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, j => tip (vals j)
  | k + 1, j => fork (level d vals k j) (level d vals k (j + 2 ^ (d - k - 1)))

theorem fork_even (l r : Nat → Nat) (i : Nat) (h : i % 2 = 0) : fork l r i = l (i / 2) := by
  have hl : Nat.land i 1 = i % 2 := Nat.and_one_is_mod i
  have hs : Nat.shiftRight i 1 = i / 2 ^ 1 := Nat.shiftRight_eq_div_pow i 1
  unfold fork
  rw [hl, h, hs]
  simp

theorem fork_odd (l r : Nat → Nat) (i : Nat) (h : i % 2 = 1) : fork l r i = r (i / 2) := by
  have hl : Nat.land i 1 = i % 2 := Nat.and_one_is_mod i
  have hs : Nat.shiftRight i 1 = i / 2 ^ 1 := Nat.shiftRight_eq_div_pow i 1
  unfold fork
  rw [hl, h, hs]
  simp only [pow_one]
  rfl

theorem level_apply (d : Nat) (vals : Nat → Nat) (k : Nat) (hk : k ≤ d) (j i : Nat) :
    level d vals k j i = vals (j + 2 ^ (d - k) * (i % 2 ^ k)) := by
  induction k generalizing j i with
  | zero =>
    have h0 : i % 2 ^ 0 = 0 := by rw [pow_zero]; exact Nat.mod_one i
    rw [h0]
    simp [level, tip]
  | succ k ih =>
    have hk' : k ≤ d := by omega
    have hdk : d - k = (d - (k + 1)) + 1 := by omega
    have hd : d - k - 1 = d - (k + 1) := by omega
    have he : 2 ^ (d - k) = 2 * 2 ^ (d - (k + 1)) := by rw [hdk, pow_succ]; ring
    have hmod : i % 2 ^ (k + 1) = i % 2 + 2 * (i / 2 % 2 ^ k) := by
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have e1 : level d vals (k + 1) j i = level d vals k j (i / 2) := by
        show fork _ _ i = _
        exact fork_even _ _ i h0
      rw [e1, ih hk' j (i / 2), hmod, h0, he]
      congr 1
      ring
    · have e1 : level d vals (k + 1) j i = level d vals k (j + 2 ^ (d - k - 1)) (i / 2) := by
        show fork _ _ i = _
        exact fork_odd _ _ i h1
      rw [e1, ih hk' (j + 2 ^ (d - k - 1)) (i / 2), hmod, h1, he, hd]
      congr 1
      ring

theorem root_apply (d : Nat) (vals : Nat → Nat) (i : Nat) :
    level d vals d 0 i = vals (i % 2 ^ d) := by
  rw [level_apply d vals d (Nat.le_refl d) 0 i]
  simp

#print axioms level_apply
#print axioms root_apply
end Uniform2754.LightTreeLookup
