import Uniform2754ChainRadiusProofJointOwnerGrid22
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
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1500000

def ownedPrice22 (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) :=
    ((gridTotal W freq k L true + gridTotal W freq k L false : ℕ):ℚ) /
      ((2 * gridScale k L:ℕ):ℚ)

theorem gridEndBill (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) :
    billEnd 16 k L 0 false false (degreeQuote W freq) ≤ ownedPrice22 W freq k L := by
  have e (m : Mask) : degreeQuote W freq m 1 = degreeQuote W freq m 0 := rfl
  simp only [billEnd,noDue22,endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,
    sum_add_distrib,←sum_div,sum_sub_distrib,e]
  have plus := add_le_add (gridSum W freq k L true 0) (gridSum W freq k L false 0)
  unfold ownedPrice22
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (2:ℚ),div_mul_eq_div_div,add_div]
  linarith only [plus]

theorem gridPay22 [Fact _root_.Uniform2754.WarmReplay] (W : FullGrid) (paid : DegreePaid W)
    {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      ownedPrice22 W (pickFrequency 0 g p) w.k (Paired.load p) :=
  (panelByCell (i:=0) (d:=0) (incoming:=false) (first:=false) (by decide) h hp
    (fullProfile (LatePair.possible h hp 0) paid)).trans (gridEndBill _ _ _ _)

#print axioms gridPay22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
