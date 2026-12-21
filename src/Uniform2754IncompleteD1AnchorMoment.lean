import Uniform2754IncompleteD1GroupIndex
import Uniform2754IncompleteD1SelectedPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open Layout _root_.Uniform2754.D1.Fresh

/-- The input from the population-dependent prefix calculation. Only the
selected loads require separate numerical bounds. -/
structure ClassEnvelope (k : Fin 3) (j : Fin 44) (z : ℕ × ℕ) (price : ℕ → ℚ) where
  coefficient : ℕ → ℚ
  shape : Shape z.1 coefficient
  cover : ∀ q ≤ 28, z ∈ classes q →
    groupMass k j q z ≤ _root_.Uniform2754.D1.Fresh.basis (Event.width k) q z.1 * coefficient q
  checked : ∀ a ∈ 28::plan j k, z.1 ≤ a →
    _root_.Uniform2754.D1.Fresh.basis (Event.width k) a z.1 * coefficient a ≤ price a

theorem ClassEnvelope.bound {k : Fin 3} {j : Fin 44} {z : ℕ × ℕ} {price : ℕ → ℚ}
    (e : ClassEnvelope k j z price) {q : ℕ} (le : q ≤ 28) (mem : z ∈ classes q) :
    groupMass k j q z ≤ selectedPrice (Event.width k) z.1 q (plan j k) price := by
  have hu : (1:ℚ) < Event.width k := by
    exact_mod_cast (show 1 < Event.width k by fin_cases k <;> decide)
  exact (e.cover q le mem).trans
    (selectedBound e.shape hu ((classMem _ _).mp mem).1 le _ _ e.checked)

theorem anchorMoments (k : Fin 3) (j : Fin 44) (i : Fin 28)
    (prices : ℕ × ℕ → ℕ → ℚ) (cost : ℕ × ℕ → ℕ) (w : ℕ) (scale : ℚ) (hs : 0 ≤ scale)
    (room : (1 + ∑ z ∈ classes (i.val+1), cost z) * 9^(i.val+1) < 2^w)
    (proof : ∀ z ∈ classes (i.val+1), ClassEnvelope k j z (prices z))
    (round : ∀ z ∈ classes (i.val+1),
      selectedPrice (Event.width k) z.1 (i.val+1) (plan j k) (prices z) * scale ≤ cost z)
    (d : ℕ) :
    (moments j k i d : ℚ) * scale ≤
      (d.factorial : ℚ) * _root_.Uniform2754.SideEval.Wide.digit w d
        (profileSum (classes (i.val+1)) cost (classRates (i.val+1)) w) * rateScale k j ^ d := by
  apply momentGroups k j i cost w scale hs room _ d
  intro z hz
  exact (mul_le_mul_of_nonneg_right ((proof z hz).bound i.isLt hz) hs).trans (round z hz)

#print axioms anchorMoments
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
