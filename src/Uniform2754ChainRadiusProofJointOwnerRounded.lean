import Uniform2754ChainRadiusProofJointOwnerWidths22
import Uniform2754ChainRadiusProofJointOwnerBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

def roundedBook (R : ℕ) : TariffBook :=
  fun i n d _ _ m μ b s A p t bit D k =>
    ⌈sharedTable n (Event.width i) d m s μ b A (tableDefault n d m s μ b A) p t bit D k * R⌉₊

theorem ceilAt (x : ℚ) (R : ℕ) (hr : 0 < R) :
    x ≤ (⌈x*R⌉₊:ℚ)/R :=
  (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr (Nat.le_ceil _)

theorem roundedPaid (R : ℕ) (hr : 0 < R) : TariffBookPaid R (roundedBook R) := by
  intro i n d inc fst lo hi m hm s μ f low high cap b lim A ha p hp t ht bit D hd k hk hot cold
  exact ceilAt _ R hr

def insertGrid (W : FullGrid) (B : TariffBook) : TariffBook :=
  fun i n d inc fst m μ =>
    if n=22 ∧ d=0 ∧ inc=false ∧ fst=false ∧ μ=0 then gridWord W m
    else B i n d inc fst m μ

theorem joinPaid {W : FullGrid} (paid : DegreePaid W) {B : TariffBook}
    (remainder : TariffBookPaid gridUnit B) :
    TariffBookPaid gridUnit (insertGrid W B) := by
  intro i n d inc fst lo hi m hm s μ f low high cap
  unfold insertGrid
  split
  · rename_i e
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact payAllWidths W paid (Event.width i) m hm s
  exact remainder i n d inc fst lo hi m hm s μ low high cap

theorem joinRounded {W : FullGrid} (paid : DegreePaid W) :
    TariffBookPaid gridUnit (insertGrid W (roundedBook gridUnit)) :=
  joinPaid paid (roundedPaid _ (by decide))

#print axioms joinRounded
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
