import Uniform2754ChainRadiusProofJointSparse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! UNTESTED. Binomial closed form of the sleepy table.  `sleepy f n k j` first spends `k` rounds with the
factor `8` on the shifted branch and then `n-k` rounds with the factor `1`; hence, for `n = m + k`,
`sleepy f (m+k) k j = ∑ a ≤ k, ∑ b ≤ m, C(k,a) 2048^(k-a) 8^a * C(m,b) 2048^(m-b) * f (j+a+b)`,
the coefficient form of `(2048+8X)^k (2048+X)^m` applied to the shifts of `f`.  All proofs are explicit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
noncomputable section
namespace SleepyPascal

theorem pascal_step (g : ℕ → ℕ) (c d n : ℕ) :
    ∑ b ∈ range (n+1+1), (n+1).choose b * c^(n+1-b) * d^b * g b =
      c * ∑ b ∈ range (n+1), n.choose b * c^(n-b) * d^b * g b +
        d * ∑ b ∈ range (n+1), n.choose b * c^(n-b) * d^b * g (b+1) := by
  have hlow : ∑ b ∈ range (n+1), n.choose (b+1) * c^(n-b) * d^(b+1) * g (b+1) =
      c * ∑ b ∈ range n, n.choose (b+1) * c^(n-(b+1)) * d^(b+1) * g (b+1) := by
    have hz : n.choose (n+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
    rw [sum_range_succ, hz, mul_sum]
    simp only [zero_mul, add_zero]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.mp hb
    have e : n - b = (n-(b+1)) + 1 := by omega
    rw [e]
    ring
  have e1 : ∑ b ∈ range (n+1+1), (n+1).choose b * c^(n+1-b) * d^b * g b =
      ∑ b ∈ range (n+1), (n+1).choose (b+1) * c^(n+1-(b+1)) * d^(b+1) * g (b+1) +
        (n+1).choose 0 * c^(n+1-0) * d^0 * g 0 :=
    sum_range_succ' (fun b => (n+1).choose b * c^(n+1-b) * d^b * g b) (n+1)
  have e2 : ∑ b ∈ range (n+1), n.choose b * c^(n-b) * d^b * g b =
      ∑ b ∈ range n, n.choose (b+1) * c^(n-(b+1)) * d^(b+1) * g (b+1) +
        n.choose 0 * c^(n-0) * d^0 * g 0 :=
    sum_range_succ' (fun b => n.choose b * c^(n-b) * d^b * g b) n
  have e3 : ∑ b ∈ range (n+1), (n+1).choose (b+1) * c^(n+1-(b+1)) * d^(b+1) * g (b+1) =
      ∑ b ∈ range (n+1), n.choose (b+1) * c^(n-b) * d^(b+1) * g (b+1) +
        d * ∑ b ∈ range (n+1), n.choose b * c^(n-b) * d^b * g (b+1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
    ring
  rw [e1, e3, hlow, e2]
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero]
  ring

#print axioms pascal_step

theorem sleepy_zero (f : ℕ → ℕ) (n j : ℕ) :
    sleepy f n 0 j = ∑ b ∈ range (n+1), n.choose b * 2048^(n-b) * f (j+b) := by
  induction n generalizing j with
  | zero => simp [sleepy]
  | succ n ih =>
    have h : sleepy f (n+1) 0 j = 2048 * sleepy f n 0 j + sleepy f n 0 (j+1) := by
      simp [sleepy]
    have P : ∑ b ∈ range (n+1+1), (n+1).choose b * 2048^(n+1-b) * 1^b * f (j+b) =
        2048 * ∑ b ∈ range (n+1), n.choose b * 2048^(n-b) * 1^b * f (j+b) +
          1 * ∑ b ∈ range (n+1), n.choose b * 2048^(n-b) * 1^b * f (j+(b+1)) :=
      pascal_step (fun b => f (j+b)) 2048 1 n
    simp only [one_pow, mul_one, one_mul] at P
    have hB : ∑ b ∈ range (n+1), n.choose b * 2048^(n-b) * f (j+1+b) =
        ∑ b ∈ range (n+1), n.choose b * 2048^(n-b) * f (j+(b+1)) :=
      sum_congr rfl fun b _ => by rw [show j+1+b = j+(b+1) by omega]
    rw [h, ih j, ih (j+1), hB, P]

#print axioms sleepy_zero

theorem sleepy_tail (f : ℕ → ℕ) (m k j : ℕ) :
    sleepy f (m+k) k j =
      ∑ a ∈ range (k+1), k.choose a * 2048^(k-a) * 8^a * sleepy f m 0 (j+a) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h : sleepy f (m+(k+1)) (k+1) j = 2048 * sleepy f (m+k) k j + 8 * sleepy f (m+k) k (j+1) := by
      show sleepy f ((m+k)+1) (k+1) j = _
      simp [sleepy]
    have P : ∑ a ∈ range (k+1+1), (k+1).choose a * 2048^(k+1-a) * 8^a * sleepy f m 0 (j+a) =
        2048 * ∑ a ∈ range (k+1), k.choose a * 2048^(k-a) * 8^a * sleepy f m 0 (j+a) +
          8 * ∑ a ∈ range (k+1), k.choose a * 2048^(k-a) * 8^a * sleepy f m 0 (j+(a+1)) :=
      pascal_step (fun a => sleepy f m 0 (j+a)) 2048 8 k
    have hB : ∑ a ∈ range (k+1), k.choose a * 2048^(k-a) * 8^a * sleepy f m 0 (j+1+a) =
        ∑ a ∈ range (k+1), k.choose a * 2048^(k-a) * 8^a * sleepy f m 0 (j+(a+1)) :=
      sum_congr rfl fun a _ => by rw [show j+1+a = j+(a+1) by omega]
    rw [h, ih j, ih (j+1), hB, P]

#print axioms sleepy_tail

/-- The sleepy table as a double binomial sum of shifts of `f`. -/
theorem sleepy_pascal (f : ℕ → ℕ) (m k j : ℕ) :
    sleepy f (m+k) k j =
      ∑ a ∈ range (k+1), ∑ b ∈ range (m+1),
        (k.choose a * 2048^(k-a) * 8^a) * (m.choose b * 2048^(m-b)) * f (j+a+b) := by
  rw [sleepy_tail]
  refine sum_congr rfl fun a _ => ?_
  rw [sleepy_zero, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

theorem sleepy_pascal_of_le (f : ℕ → ℕ) {n k : ℕ} (hk : k ≤ n) (j : ℕ) :
    sleepy f n k j =
      ∑ a ∈ range (k+1), ∑ b ∈ range (n-k+1),
        (k.choose a * 2048^(k-a) * 8^a) * ((n-k).choose b * 2048^(n-k-b)) * f (j+a+b) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + k := ⟨n-k, by omega⟩
  subst hm
  rw [Nat.add_sub_cancel]
  exact sleepy_pascal f m k j

#print axioms sleepy_pascal
#print axioms sleepy_pascal_of_le
end SleepyPascal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
