import Uniform2754CompleteRankValue
import Uniform2754CompleteMenuGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

open CarrierFinite

def rankDivisor (d u v : ℕ) :=
  (16 * Paths.radix (d/4)) ^ (u+v) * Paths.radix (d/4) * v.factorial

def rankGrid (U : ℕ) : RankNumbers :=
  fun d u v i m => roundAbove (rankValue d u v i m * U) (rankDivisor d u v)

theorem round_fraction (x y U : ℕ) (hy : 0 < y) (hu : 0 < U) :
    (x : ℚ) / y ≤ (roundAbove (x*U) y : ℚ) / U := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (roundAbove_spec (x*U) y hy).1

theorem rank_cap {U d : ℕ} (hu : 0 < U) (lo : 4 ≤ d) (hi : d < 36)
    (p : Rolling.Census) (σ : CarrierAccept.Shape)
    (fit : fitsSize n p σ) (ok : shapeValid σ) (m : CarrierFinite.Mask)
    (hm : m ∈ CarrierFinite.masks) :
    (rankPoly n d σ m).value ≤ (rankAt (rankGrid U) d σ m : ℚ) / U := by
  have sz := fit.2.1
  rw [rankValue_eq (by omega) (by omega) (by omega) ok m hm]
  exact round_fraction _ _ _ (scale_pos ..) hu

theorem grid_of_slots {U V d : ℕ} {T : SlotNumbers}
    (hu : 0 < U) (lo : 4 ≤ d) (hi : d < 36)
    (slot : ∀ p σ, fitsSize n p σ → shapeValid σ → ∀ m ∈ CarrierFinite.masks,
      (slotPoly CompletePolicy.defaultBudget q f d (CompletePolicy.defaultPolicy q) p σ m).value ≤
        (slotAt T d p σ m : ℚ) / V) :
    MenuCaps n q f d U V (rankGrid U) T :=
  ⟨rank_cap hu lo hi,slot⟩

#print axioms grid_of_slots

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
