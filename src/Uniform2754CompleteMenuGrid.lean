import Uniform2754CompleteDegreeGrid
import Uniform2754CompleteFeasible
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

/-- Rank rows use the starting counts and number of survivors. Marker rows
use the head count and total number opened, together with the three mark counts. -/
abbrev RankNumbers := ℕ → ℕ → ℕ → ℕ → CarrierFinite.Mask → ℕ
abbrev SlotNumbers := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CarrierFinite.Mask → ℕ

def rankAt (A : RankNumbers) (d : ℕ) (σ : CarrierAccept.Shape) :=
  A d σ.1 σ.2.1 σ.2.2.1

def slotAt (B : SlotNumbers) (d : ℕ) (p : Rolling.Census) (σ : CarrierAccept.Shape) :=
  B d (p.b+p.c+p.d) (σ.1+σ.2.1) σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2

def menuNumbers (n : ℕ) (A : RankNumbers) (B : SlotNumbers) (d : ℕ) : MenuGrid :=
  fun p σ => if fitsSize n p σ ∧ shapeValid σ then
    ∑ m ∈ CarrierFinite.masks, rankAt A d σ m * slotAt B d p σ m else 0

structure MenuCaps (n q f d U V : ℕ) (A : RankNumbers) (B : SlotNumbers) : Prop where
  rank : ∀ p σ, fitsSize n p σ → shapeValid σ → ∀ m ∈ CarrierFinite.masks,
    (rankPoly n d σ m).value ≤ (rankAt A d σ m : ℚ) / U
  slot : ∀ p σ, fitsSize n p σ → shapeValid σ → ∀ m ∈ CarrierFinite.masks,
    (slotPoly CompletePolicy.defaultBudget q f d (CompletePolicy.defaultPolicy q) p σ m).value ≤
      (slotAt B d p σ m : ℚ) / V

theorem MenuCaps.bound {d U V : ℕ} {A : RankNumbers} {B : SlotNumbers}
    (h : MenuCaps n q f d U V A B) :
    BinBound (n:=n) CompletePolicy.defaultBudget q f d (CompletePolicy.defaultPolicy q)
      (rationalMenu (U*V) (menuNumbers n A B d)) := by
  refine sizedBound _ _ _ _ _ _ _ (fun p σ => by unfold rationalMenu;positivity) ?_
  intro p σ fit valid
  simp only [rationalMenu,menuNumbers,if_pos (And.intro fit valid),Nat.cast_sum,
    Nat.cast_mul,sum_div,wordMenu]
  refine sum_le_sum fun m hm => ?_
  rw [← div_mul_div_comm]
  exact mul_le_mul (h.rank p σ fit valid m hm) (h.slot p σ fit valid m hm)
    (sum_nonneg (slotPoly _ _ _ _ _ _ _ _).nn) (by positivity)

#print axioms MenuCaps.bound

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
