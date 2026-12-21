import Uniform2754IncompleteD1RootFactors
import Uniform2754IncompleteD1FamilyFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

theorem rootMono (r : Row) {f g : State → ℚ} (le : ∀ s, f s ≤ g s) :
    root r f ≤ root r g := by
  unfold root
  apply List.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (le _) (by positivity)

def anchorCost (price : Price) (r : Row) (z : ℕ × ℕ) :=
  root r (unrestricted price r z (r.last+1))

theorem rootBound (price : Price) (r : Row) (z : ℕ × ℕ)
    (hw : 1 < r.width) (short : r.last ≤ 27) (N : ℕ) :
    ∃ g, Shape z.1 g ∧ ∀ q ≤ N,
      root (atLoad r q) (familyFold price r z (r.last+1) q) = basis r.width q z.1 * g q ∧
      basis r.width q z.1 * g q ≤ anchorCost price (atLoad r q) z := by
  obtain ⟨g,shape,eq⟩ := rootShape hw (familyShape price short z (r.last+1)) N
  refine ⟨g,shape,fun q h => ⟨eq q h,?_⟩⟩
  rw [←eq q h]
  exact rootMono _ (familyLe price r z (r.last+1) q)

#print axioms rootBound
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
