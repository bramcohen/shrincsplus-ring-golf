import Uniform2754ChainRadiusProofJointShiftGroupPaid
import Uniform2754ChainRadiusProofJointShiftReady
import Uniform2754ChainRadiusProofJointOwnerUnmuted
import Uniform2754ChainRadiusProofJointOwnerBookMenu
import Uniform2754ChainWarmProofPrune
import Uniform2754ChainRimBooks
import Uniform2754ChainRadiusProofJointMonotoneCore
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000


def chosenFees (R n : ℕ) (d : Fin 4) (m : Mask) (f : ℕ) : Tariffs :=
  if f=0 then basicWords n d m R else groupWords f n d m R

def oneBook (R : ℕ) : TariffBook :=
  fun _ n d inc _ m _ => chosenFees R n d m (Partial.due inc d m).card

theorem onePaid {R : ℕ} (hr : 0 < R) : TariffBookPaid R (oneBook R) := by
  intro i n d inc fst lo hi m hm s μ f low high cap
  have ok := groupedPaid hr i n d inc fst lo hi m hm s μ low high cap
  have eq : (Partial.due inc d m).card=0 ↔ μ=0 := by change f=0 ↔ μ=0; omega
  simpa only [oneBook,chosenFees,groupedBook,unmuted,groupsPaid,eq] using ok

theorem flatSelect (n b c f s : ℕ) (x : ℚ) :
    selectPrice n b c f s (fun _ => x) =
      if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then x else 0 := by
  unfold selectPrice
  split
  · exact le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl))
      (Finset.le_sup' (fun _ => x) (mem_range.mpr (Nat.zero_lt_succ _)))
  rfl

theorem oneQuote (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (c : ℕ)
    (freq : Code → ℕ) (m : Mask) (a s : ℕ) :
    bookQuote R (oneBook R) i n d inc fst c freq m a s =
      let f := (Partial.due inc d m).card
      let b := mass freq (fun _ => 1)
      if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
        tariffPrice freq s R (chosenFees R n d m f) else 0 := by
  exact flatSelect n (mass freq (fun _ => 1)) c (Partial.due inc d m).card s
    (tariffPrice freq s R (chosenFees R n d m (Partial.due inc d m).card))
#print axioms onePaid
#print axioms oneQuote
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
