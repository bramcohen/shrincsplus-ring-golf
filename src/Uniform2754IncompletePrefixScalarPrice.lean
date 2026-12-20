import Uniform2754IncompletePrefixMix
import Uniform2754IncompletePrefixColumnProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def ScalarPrice (d : ↥(catalog j k L q)) (s : Finset Spot) (p a : ℚ) :=
  ∃ B : Fin q → ℚ, (∀ i, 0 ≤ B i) ∧
    (∀ i ∈ (plain d).old, ∑ z ∈ s, flat d i z ≤ B i) ∧
    (1/2:ℚ)^(plan d).pattern.bits * ((plain d).old.map fun i => p+B i).prod ≤ a

theorem scalarPrice (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(catalog j k L q)) (s : Finset Spot)
    {a : ℚ} {w : ℕ → ℚ} (pos : ∀ e ∈ range (q+1-s.card), 0 ≤ w e)
    (cap : ScalarPrice d s p a) :
    (1/2:ℚ)^(plan d).pattern.bits * (D.moment (plan d).pattern.degree * columns (flat d) s) ≤
      mixed M p q s.card a w := by
  obtain ⟨B,nn,le,top⟩ := cap
  have lim := columnProduct D M p hp stored d s s.card le_rfl B nn le
  rw [Nat.sub_self,pow_zero,mul_one] at lim
  refine (mul_le_mul_of_nonneg_left lim (by positivity)).trans ?_
  unfold mixed
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun e he =>
    mul_nonneg (pos e he) (by positivity)))
  rw [mul_comm (premium M q s.card p : ℚ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right top (by positivity)

#print axioms scalarPrice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
