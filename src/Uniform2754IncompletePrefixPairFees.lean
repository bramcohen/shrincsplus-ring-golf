import Uniform2754IncompletePrefixPaired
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

def markedFee (p : ℚ) (B : Spot → ℚ) (z : Spot) :=
  if z.1 = 10 then GapEdges.aliasFee z * (1+B z/p)
  else if z.1 < 10 ∧ (z.2 = 0 ∨ z.2 = size z.1) then p * GapEdges.sourcePrice z
  else 0

variable {p : ℚ} {B : Spot → ℚ}

theorem markedNN (hp : 0 < p) (hb : ∀ z, 0 ≤ B z) (z : Spot) : 0 ≤ markedFee p B z := by
  unfold markedFee
  split
  · exact mul_nonneg (GapEdges.aliasNN _) (add_nonneg zero_le_one (div_nonneg (hb _) hp.le))
  split
  · exact mul_nonneg hp.le (zero_le_one.trans (GapEdges.sourceOne z))
  exact le_rfl

theorem edgeFee (hp : 0 < p) (hb : ∀ z, 0 ≤ B z) {t z : Spot}
    (age : z.1 = 10) (side : GapEdges.sideOf t z)
    (pay : GapEdges.charge t ≤ GapEdges.sourcePrice t * GapEdges.aliasFee z) :
    GapEdges.charge t * (p + B z) ≤ markedFee p B t * markedFee p B z := by
  have onEdge : t.1 < 10 ∧ (t.2 = 0 ∨ t.2 = size t.1) :=
    ⟨side.1,side.2.imp And.left And.left⟩
  rw [markedFee,if_neg side.1.ne,if_pos onEdge,markedFee,if_pos age]
  refine (mul_le_mul_of_nonneg_right pay (add_nonneg hp.le (hb z))).trans (le_of_eq ?_)
  field_simp

#print axioms edgeFee
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
