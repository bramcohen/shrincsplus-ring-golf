import Uniform2754OrderedContractRows
import Uniform2754OrderedExactPhase
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}

open Reentry.Uniform2754.HighSource.Rolling

open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

theorem centerRow (lag : ℕ) (l : Lane) :
    row (.center lag) l =
      (1/(2:ℚ)^lag) * select (fun b => b=true) (fun _ => 1) l +
      (1-1/(2:ℚ)^lag) * select (fun b => b=false) (usedRate (2/2048)) l := by
  let W := fun i => 1/(2:ℚ)^depth lag i
  have inRange : lag ∈ Iic lag := mem_Iic.mpr le_rfl
  have last : W lag = 1 / 2^lag := by simp [W,depth]
  have left : ∑ i ∈ (Iic lag).erase lag, W i = 1-1/(2:ℚ)^lag := by
    rw [←last,eq_sub_iff_add_eq,sum_erase_add _ _ inRange]
    exact phaseWeights lag
  change (∑ i ∈ Iic lag, W i * select (portionAccept lag i) (portionFee lag i) l) = _
  rw [←sum_erase_add _ _ inRange,add_comm,last,←left,sum_mul]
  congr 1
  · simp [portionAccept,portionFee]
  refine sum_congr rfl fun i hi => ?_
  simp only [portionAccept,portionFee,if_neg (mem_erase.mp hi).1]

theorem center (j lag : ℕ) :
    step (row (statusChoice j lag .centered)) =
      (1/(2:ℚ)^lag) • single .centered +
      (1-1/(2:ℚ)^lag) • (1 + (2/2048:ℚ) • ordinary) := by
  rw [← hot, ← cold, ← step_scale, ← step_scale, ← step_add]
  exact congrArg step (funext (centerRow lag))

#print axioms center
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
