import Uniform2754IncompletePrefixSideRates
import Uniform2754IncompletePrefixOutlineInvoice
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

theorem scalarInvoice (m q L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    (cap : unitTotal m q L P.p (scalarBonus L h c b P.p) ≤ (P.scalar : ℚ)) :
    Nonempty (OutlineInvoice (reduced m q L) q L h c P) := by
  have hp : 0 < (P.p : ℚ) := P.positive
  refine ⟨⟨scalarCost L h c b P.p,fun _ _ => 0,?_,fun _ _ _ _ => le_rfl,
    (scalarSide m q L h c nn hp).trans cap,?_,fun _ _ => ⟨b,nn,Or.inr le_rfl⟩⟩⟩
  · intro o _
    rw [scalarFactor L h c b hp]
    exact mul_nonneg (by positivity) (trailNN _ (fun z =>
      zero_le_one.trans (scalarBonusOne L h c nn hp.le o.start z)) _)
  intro e _
  rw [sum_const_zero]
  exact (P.degree e).property

#print axioms scalarInvoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
