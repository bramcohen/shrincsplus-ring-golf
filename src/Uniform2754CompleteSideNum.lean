import Uniform2754CompleteOffer
import Uniform2754CompleteRankMoment
import Alias29ContactsPairCDF
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}


def runNum (r : Run) : ℕ := 2 ^ (4 - (r.finalBit - r.first))

theorem runDen {r : Run} (hr : r.valid) (ne : r ≠ .dark) :
    runPart r = (runNum r : ℚ)/16 := by
  have w : r.finalBit - r.first ≤ 4 := by
    cases r <;> simp only [Run.valid,Run.finalBit,Run.first] at * <;> omega
  rw [runPart,if_neg ne,runNum]
  generalize r.finalBit - r.first = k at *
  interval_cases k <;> norm_num

def sideNum (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) (c b : Bool) : ℕ :=
  ∑ r ∈ (choicesFor c).filter (fun r => (r.atSlot 3).live = b),
    Paired.oneCount j.val (.plain r) (ceilingDigits j D y) * runNum r

def sideDen (j : Fin 11) : ℕ := 16 * Paths.radix j.val

theorem sideNum_eq (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) (c b : Bool) :
    sideRate (quietPart j D y) c b = (sideNum j D y c b : ℚ) / sideDen j := by
  rw [sideRate,sideNum,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun r h => ?_
  have mem : r ∈ runList4 := (mem_filter.mp (mem_filter.mp h).1).1
  have hr : r.valid := (mem_filter.mp mem).2
  have ne : r ≠ .dark := by
    intro e
    subst r
    simp [runList4] at mem
  rw [quietPart,runDen hr ne,quietRate,avg,Nat.cast_mul,
    Paired.countValue _ _ _ (ceiling_le j D y)]
  simp only [RankDraw,Fintype.card_fin,Paired.Choice.run,quiet_offer j D y _ hr ne,
    sideDen,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms sideNum_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
