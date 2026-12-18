import Uniform2754ChainRadiusProofJointOwnerFamily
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

theorem checkGrid (W : FullGrid) (paid : DegreePaid W) (m : Mask) (s : ℕ) :
    FirstCheck 22 0 m s gridUnit (gridWord W m) := by
  intro b lim A ha p hp t ht bit D hd k hk hot cold
  refine (degreeRow (m:=m) bit lim hp ht hd hk hot cold paid).trans ?_
  simp only [degreePrice,gridWord,gridUnit]
  split <;> simp

theorem payAllWidths (W : FullGrid) (paid : DegreePaid W) (u : ℕ) (m : Mask)
    (hm : m ∈ Paired.Duty.selected 0 false false) (s : ℕ) :
    TariffCheck 22 u 0 m s 0 gridUnit (gridWord W m) :=
  firstCheckPaid (by decide) (by decide) (eligible22 m hm) (checkGrid W paid m s)

theorem widthProfile (W : FullGrid) (paid : DegreePaid W) (u : ℕ)
    {w : Window} {E L : ℕ} {freq : Code → ℕ} (P : Possible 22 0 w E L freq)
    (ed : LatePair.decode (22-w.k-E-L) w.x (tierSize freq 2) (tierSize freq 3) (flags freq) = freq) :
    ValidCell 22 u 0 false false (E+L) freq
      (fun m _ s => (ownedCell W (upperProfile 22 0 w E L (flags freq)) m s:ℚ) / gridUnit) := by
  intro m hm t s
  refine ⟨by positivity, ?_⟩
  intro μ hμ
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  simp only [offeredAt,hn] at hμ
  have e : μ=0 := by omega
  subst μ
  have lim : s + mass freq (fun _ => 1) ≤ 22 := by omega
  have eq : tariffPrice freq s gridUnit (gridWord W m) =
      (ownedCell W freq m s:ℚ) / gridUnit := by
    simp only [tariffPrice,ownedCell,if_pos lim]
  have h := tariffHist P (by decide) (by omega) (payAllWidths W paid u m hm s)
  rw [eq] at h
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (envelopeValue P ed W m s))
    (Nat.cast_nonneg _))
#print axioms widthProfile
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
