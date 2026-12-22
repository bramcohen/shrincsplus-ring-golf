import Uniform2754ChainRadiusProofJointWeightedStay22
import Uniform2754ChainRadiusProofJointMixedPanel22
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
open _root_.RadiusMini.Bias Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def bareFee22 (W : MixedGrid) (s A p t : ℕ) : Channel := fun bit D k =>
  if D ≤ 1 then 0 else
    (W s p D (if bit then t else t-1) (A-t-k) : ℚ) / ((2^320:ℕ):ℚ)

def mixedRaw22 (W : MixedGrid) (freq : Code → ℕ) (s : ℕ) :=
  let A := mass freq (fun c => c.2.2.2)
  max 0 (lookup 8 A freq (bareFee22 W s A))

theorem mixedScale22 (W : MixedGrid) (freq : Code → ℕ) (m : Mask) (t s : ℕ) (hs : s ≤ 14) :
    blendedQuote W freq m t s = multiplier m * (mixedRaw22 W freq s/1000000) := by
  simp only [blendedQuote,if_pos hs,mixedRaw22]
  rw [←mul_div_assoc, mul_div_right_comm, mul_max_of_nonneg _ _ (by positivity),mul_zero]
  apply congrArg (max 0)
  simp only [lookup,dotCost,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun D _ => sum_congr rfl fun k _ => ?_
  simp only [blendedPrice,bareFee22,Nat.cast_mul]
  split
  · simp
  push_cast
  ring

def mixedDot22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ) :=
  (∑ s ∈ range 15, (bucket22 k e v s:ℚ) * (mixedRaw22 W freq s/1000000)) / 23120^15

theorem mixedSum22 (k e : ℕ) (v : Bool) (W : MixedGrid) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k (amounts k e) ∅ v m (blendedQuote W freq m t)) =
        mixedDot22 k e v W freq := by
  have d : commonUnit 7 k (amounts k e) = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  simp only [Paired.unitEq,h,d,←sum_div,mixedDot22]
  rw [sum_comm]
  refine congrArg (fun x : ℚ => x / 23120^15) (sum_congr rfl fun s hs => ?_)
  have hle : s ≤ 14 := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [←bucket22_eq _ _ _ h _ hle,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mixedScale22 _ _ _ _ _ hle,Nat.cast_mul,mul_assoc]

theorem mixedBill22 (k e : ℕ) (W : MixedGrid) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) :
    billEnd 16 k (amounts k e) 0 false false (blendedQuote W freq) =
      (mixedDot22 k e true W freq + mixedDot22 k e false W freq) / 2 := by
  simp only [billEnd,noDue22,endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,
    sum_add_distrib,←sum_div,sum_sub_distrib,mixedSum22 k e _ W freq h]
  ring

theorem weightedMixed22 [Fact _root_.Uniform2754.WarmReplay] {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (W : MixedGrid) (fc : WeightedPrices W) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (mixedDot22 w.k (Paired.load p false) true W (pickFrequency 0 g p) +
        mixedDot22 w.k (Paired.load p false) false W (pickFrequency 0 g p)) / 2 := by
  have sz := (possible h hp 0).count
  rw [eb] at sz
  have f : Paired.load p = amounts w.k (Paired.load p false) := by
    funext x
    cases x
    · rfl
    change Paired.load p true = 14-w.k-Paired.load p false
    omega
  have eq : populationSize w.k (amounts w.k (Paired.load p false)) = 14 := by
    rw [←f]
    change w.k+Paired.load p false+Paired.load p true = 14
    omega
  have a := panelByCell (i:=0) (d:=0) (incoming:=false) (first:=false) (by decide) h hp
    (weightedProfile (LatePair.possible h hp 0) eb fc)
  rw [show Event.width 0 = 16 by rfl,f,mixedBill22 _ _ _ _ eq] at a
  exact a
#print axioms weightedMixed22

end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
