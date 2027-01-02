import Uniform2754ChainRadiusProofJointShiftGroupTerm
import Uniform2754ChainRadiusProofJointShiftGroupDigits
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

theorem oneDirectG {f μ u s b A p t D k : ℕ} {bit : Bool}
    (pos : 0 < μ) (hi : n ≤ 28) (low : f ≤ μ) (high : μ ≤ 2*f) (cap : μ ≤ n-b)
    (lim : s+b ≤ n) (ha : A ≤ b) (hp : p ≤ b) (ht : t ≤ p)
    (hD : D ≤ b-p) (M : Table n d m s μ b A) :
    sharedTable n u d m s μ b A M p t bit D k ≤ numericTableG f (2^500) n d m s b A p t bit D k := by
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine le_trans ?_ (rowsUpperG f hu s b A p t lim ha bit D k hD)
  refine (groupEnvelope pos low high u s b A cap
    (bandRank (2^500) s) M p t (by omega) ht (fun v y hy j _ => bandRankOk u hu (by omega) hy v j)
    bit (by omega) k).trans ?_
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have ok : D+(neutral n d s μ b A p t j).ctx.extra ≤ n := by
    change D+(n-s-p-(b-p)) ≤ n
    omega
  dsimp only [atRank]
  rw [pricedTermEqG f _ _ _ _ _ _ _ _ ok]
  simp only [pricedTermG,neutral,adjust,compressed,le_refl]


def groupWords (μ n : ℕ) (d : Fin 4) (m : Mask) (R : ℕ) : Tariffs :=
  fun b s A p t bit D k =>
    topDiv (directTableG μ (2^500) n d m s b A p t bit D k) R (common (2^500) n)

def groupsPaid (R : ℕ) : TariffBook :=
  fun _ n d inc _ m _ => groupWords (Partial.due inc d m).card n d m R

theorem groupPositive {R : ℕ} (hr : 0 < R) : PositivePaid R (groupsPaid R) := by
  intro i n d inc fst lo hi m hm s μ f pos low high cap b lim A ha p hp t ht bit D hd k hk hot cold
  have hc : 0 < common (2^500) n := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  refine (oneDirectG (n:=n) (d:=d) (u:=Event.width i) (m:=m) (b:=b) (s:=s) (p:=p) (t:=t)
    (bit:=bit) (D:=D) (k:=k) pos hi low high (by omega) (by omega) ha hp ht hd _).trans ?_
  exact topDivEnough _ R _ hr hc

def groupedBook (R : ℕ) : TariffBook := unmuted R (groupsPaid R)
theorem groupedPaid {R : ℕ} (hr : 0 < R) : TariffBookPaid R (groupedBook R) :=
  unmutedPaid hr (groupPositive hr)

#print axioms groupedPaid
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
