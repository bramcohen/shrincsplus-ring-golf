import Uniform2754IncompletePrefixExtend
import Uniform2754IncompleteReuse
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

namespace Stem.Ledger
theorem premiumPad (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (c d r : ℕ) (enough : c ≤ d+r) :
    ((p:ℚ)^c * D.moment d) * falling (q-d) r ≤
      ((premium M q c p : ℚ) * (p:ℚ)^d) * (p:ℚ)^r := by
  have low : D.moment (d+r) ≤ Stopped.leaf M q c d r := by
    unfold Stopped.leaf
    split
    · rename_i h
      exact stored _ h.2
    exact le_of_eq (D.vanish (by omega))
  have balance : d+r = c+(d+r-c) := by omega
  have lim := (D.pad d r).trans (low.trans (Stopped.premiumBound M p hp q c d r _ balance))
  rw [mul_assoc,mul_comm (D.moment d),mul_assoc _ ((p:ℚ)^d),←pow_add, balance]
  rw [pow_add,mul_left_comm (premium M q c p : ℚ)]
  exact mul_le_mul_of_nonneg_left lim (by positivity)

#print axioms premiumPad
end Stem.Ledger
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
