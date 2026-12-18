import Uniform2754ChainRimDirect
import Uniform2754SmallDueTable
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

variable {i : Fin 3} {n : ℕ} {d : Fin 4} {m : Mask} {g : Fin n → Status}
    {r : Fin n → Choice} {p : Pick (Fin n)} {choose : Guide}

abbrev PriceBook (n : ℕ) := Mask → (Fin n → Choice) → (Fin n → Run) → Mask → ℚ

def menuCost (Y : PriceBook n) : RowCost (Fin n) :=
  fun m _ r z => ∑ v : Mask,History2754.coeff 8 (Choice.plain ∘ z) v * max 0 (Y m r z v)

def payable (choose : Guide) (i : Fin 3) (n : ℕ) (d : Fin 4) (m : Mask)
    (g : Fin n → Status) (r : Fin n → Choice) (Y : PriceBook n) :=
  ∀ z ∈ Wide.available (Event.width i) 8 (afterwards 7 g defer r),
    Bands.activations (afterwards 7 g defer r) z < 26 →
    0 < (∏ j,Wide.fee (Event.width i) 8 (afterwards 7 g defer r j) (z j)) →
    Bands.Cohorts.Tariffs (Event.width i) n d m g r z (choose i n d m g r z) (Y m r z)

theorem dutyPlainPrice (lim : n ≤ 28) {Y : PriceBook n}
    (pay : payable choose i n d m g r Y) :
    lastKept (Event.width i) 26 (netComputed choose i n d) m g r ≤
    lastKept (Event.width i) 26 (menuCost Y) m g r := by
  unfold lastKept plainKeep
  apply sum_le_sum
  intro z hz
  have pos : 0 ≤ (∏ j,Wide.fee (Event.width i) 8 (afterwards 7 g defer r j) (z j)) :=
    prod_nonneg fun _ _ => Paired.costPos ..
  split
  · rename_i e
    rcases pos.eq_or_lt with zero|yes
    · rw [←zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ yes.le
    apply min_le_min_right
    exact tariffRow (pay z hz e yes)
  exact le_rfl
#print axioms dutyPlainPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
