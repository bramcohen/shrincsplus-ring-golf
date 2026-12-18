import RootGameCompare
namespace Short2755.Primary.RootGame.Columns
open Windows Credit Coverage RateAudit Finset Alt131.Bucket
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] (μ : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ)

def shift (a : ℕ) : Equiv.Perm (Fin 5) := Equiv.addRight (residue a 0)

theorem shift_eq (a k : ℕ) : shift a (residue 0 k) = residue a k := by
  apply Fin.ext
  change ((k + 0/524288)%5 + (0+a/524288)%5)%5 = (k+a/524288)%5
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_add, ← Nat.add_mod]

def mix (u : ℕ) (j : Fin 5) := μ.ev (fun i => g i u (shift (y i) j))

theorem nonnegative (nn : ∀ i u j, 0 ≤ g i u j) (u : ℕ) (j : Fin 5) :
    0 ≤ mix μ y g u j :=
  sum_nonneg fun i _ => mul_nonneg (μ.pos i) (nn i _ _)

theorem exchange {J : Type} (s : Finset J) (f : I → J → ℚ) :
    (∑ j ∈ s, μ.ev fun i => f i j) = μ.ev fun i => ∑ j ∈ s, f i j := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]

theorem original :
    uniform 0 (mix μ y g) = μ.ev (fun i => uniform (y i) (g i)) := by
  unfold uniform mix
  simp only [shift_eq]
  rw [RootGame.div,exchange]

theorem padded :
    rectangle (mix μ y g) = μ.ev (fun i => rectangle (g i)) := by
  unfold rectangle mix
  rw [RootGame.div]
  apply congrArg (fun z : ℚ => z / (5*((Q:ℚ)+1)))
  simp only [exchange]
  apply congrArg μ.ev
  funext i
  apply sum_congr rfl
  intro u _
  exact Equiv.sum_comp (shift (y i)) (g i u)

#print axioms original
#print axioms padded
end
end Short2755.Primary.RootGame.Columns
