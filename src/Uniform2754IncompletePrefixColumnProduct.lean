import Uniform2754IncompletePrefixPaidRoll
import Uniform2754IncompletePrefixScalar
import Uniform2754IncompletePrefixPattern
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
namespace Stem

theorem columnProduct (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(Layout.catalog j k L q))
    (s : Finset Spot) (c : ℕ) (enough : c ≤ s.card)
    (B : Fin q → ℚ) (nn : ∀ i, 0 ≤ B i)
    (cap : ∀ i ∈ (plain d).old, ∑ z ∈ s, flat d i z ≤ B i) :
    D.moment (Layout.plan d).pattern.degree * columns (flat d) s ≤
      (premium M q c p : ℚ) * (p:ℚ)^(s.card-c) *
        ((plain d).old.map fun i => (p:ℚ)+B i).prod := by
  have degree : (plain d).old.length = (Layout.plan d).pattern.degree := by
    exact (nameLength (plain d).marks).symm
  have pos : 0 < (p:ℚ) := by exact_mod_cast hp
  have roll := paidRoll D M p hp stored d s c enough
  rw [mul_assoc,mul_assoc] at roll
  have lim := scalarRoll pos.le (flatNN d) nn _ _ cap
  apply le_of_mul_le_mul_left _ (pow_pos pos c)
  rw [←degree]
  refine roll.trans ((mul_le_mul_of_nonneg_left lim (by positivity)).trans (le_of_eq ?_))
  rw [show (p:ℚ)^s.card = (p:ℚ)^c * (p:ℚ)^(s.card-c) by
    rw [←pow_add,Nat.add_sub_of_le enough]]
  ring

#print axioms columnProduct
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
