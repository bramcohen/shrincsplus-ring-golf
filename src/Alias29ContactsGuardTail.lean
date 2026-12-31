import Alias29ContactsGuardOnly
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Header.Price (guardTop guardBot)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000

def cut (k : Fin 3) := if k=0 then 71 else 74
def coarse : RawRates := fun k n => if cut k ≤ n then Load.unitCap k * guardOnly n else 0
def summand (k : Fin 3) (j : ℕ) :=
  if cut k ≤ j+1 then Load.pooled k (j+1)*guardTop (j+1) else 0
def integerSum (k : Fin 3) := ((List.range 98).map (summand k)).sum
def scalar (k : Fin 3) := Load.unitCap k / (2^200 * (guardBot:ℚ))

theorem splitTail (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then coarse k n else 0) k =
      (integerSum k:ℚ) * scalar k := by
  unfold Load.unscaled integerSum
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  dsimp only [coarse,summand]
  by_cases h : cut k ≤ j+1
  · have u : 28 < j+1 := by unfold cut at h;split at h <;> omega
    rw [if_pos u,if_pos h,if_pos h,Load.common,guardOnly,scalar,Nat.cast_mul]
    ring
  simp [h]
def pricePart (k : Fin 3) := (npos k:ℚ) * ((integerSum k:ℚ)*scalar k)
theorem exactTail : largeBill coarse = pricePart 0 + pricePart 1 + pricePart 2 := by
  simp only [largeBill,splitTail,Fin.sum_univ_three,pricePart]
theorem safeTail : largeBill coarse ≤ 27/10^6 := by
  rw [exactTail]
  decide +kernel
#print axioms safeTail
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
