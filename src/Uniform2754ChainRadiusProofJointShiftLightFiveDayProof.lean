import Uniform2754ChainRadiusProofJointShiftLightSmallTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)



namespace PackedDays

theorem cover (n : ℕ) (T : ℕ → Finset Marked) (f : Marked → ℕ) :
    ∑ s ∈ (range n).biUnion T,f s ≤ ∑ i ∈ range n, ∑ s ∈ T i, f s := by
  let A := (range n).biUnion T
  refine le_trans (b:=∑ s ∈ A,∑ i ∈ range n, if s ∈ T i then f s else 0) ?_ ?_
  · refine sum_le_sum fun s hs => ?_
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hs
    have h := single_le_sum (f:=fun j => if s ∈ T j then f s else 0)
      (fun _ _ => Nat.zero_le _) hi
    simpa only [if_pos hit] using h
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [←sum_filter]
  exact sum_le_sum_of_subset fun s hs => (mem_filter.mp hs).2

def relevant (q : ℕ) (short : Bool) : Finset Marked :=
  (range (q+1)).biUnion fun k =>
    (range (q-k+1)).biUnion fun i =>
      (range (q-k-i+1)).biUnion fun g =>
        (range ((if short then 0 else q-k-i-g)+1)).biUnion fun c =>
          (range (min i 1+1)).biUnion fun F =>
            (range (min g 1+1)).biUnion fun G =>
              (range (min c 1+1)).image fun C => (⟨⟨k,i,g,c⟩,F,G,C⟩ : Marked)

theorem youngPart (q : ℕ) : (allMarked q).image young ⊆ relevant q true := by
  intro y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  unfold allMarked at hs
  simp only [mem_biUnion,mem_image] at hs
  obtain ⟨k,hk,i,hi,g,hg,c,_,F,hF,G,hG,C,_,rfl⟩ := hs
  unfold relevant
  simp only [mem_biUnion,mem_image]
  exact ⟨k,hk,i,hi,g,hg,0,by simp,F,hF,G,hG,0,by simp,rfl⟩

def column (q : ℕ) (short : Bool) (f : Marked → ℕ) (k : ℕ) :=
  sumTo (fun i =>
    sumTo (fun g =>
      sumTo (fun c =>
        sumTo (fun F =>
          sumTo (fun G =>
            sumTo (fun C => f ⟨⟨k,i,g,c⟩,F,G,C⟩) (min c 1+1)) (min g 1+1)) (min i 1+1))
          ((if short then 0 else q-k-i-g)+1)) (q-k-i+1)) (q-k+1)

def total (q : ℕ) (short : Bool) (f : Marked → ℕ) :=
  sumTo (column q short f) (q+1)

theorem totalLe (q : ℕ) (short : Bool) (f : Marked → ℕ) :
    ∑ s ∈ relevant q short, f s ≤ total q short f := by
  simp only [relevant,total,column,sumTo_eq]
  iterate 6 refine (cover _ _ _).trans (sum_le_sum fun _ _ => ?_)
  rw [sum_image]
  intro i _ j _ h
  simpa using h

def firstDay (i : Fin 3) (q : ℕ) (P : Marked → ℕ) (s : Marked) :=
  prescribed grid (Event.width i) q 1 1 6 s * P s

def middleDay (i : Fin 3) (q : ℕ) (b : Fin 11) (W : Counter) (y : Marked) :=
  let u := Event.width i
  let v := prescribed grid u q 1 1 (b.val-1)
  sumTo (lineCost u b q (Paired.Duty.start y) false false
    (incoming q u b 14 y (encodeYoung q v y)) (W (7-(b.val+1)))) (q+1)

def price (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  if p=7 then SmallOK.price q i W P p
  else if p=0 then
    (total q false (firstDay i q P):ℚ)/((2^192 * deckUnit gridUnit i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    (total q true (middleDay i q b W):ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)

theorem priceLe (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :
    SmallOK.price q i W P p ≤ price q i W P p := by
  by_cases h : p=7
  · rw [price,if_pos h]
  simp only [price,SmallOK.price,if_neg h]
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (totalLe q false (firstDay i q P))) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((sum_le_sum_of_subset (youngPart q)).trans (totalLe q true (middleDay i q _ W)))) (Nat.cast_nonneg _)

def scaled (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  Load.commonPrice i t * (4 * (Load.unitCap i * price (t.val+1) i W P p)) * 10^6

theorem scopedLe (t : Fin 28) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :
    SmallOK.scaled t i W P p ≤ scaled t i W P p := by
  unfold scaled SmallOK.scaled
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (priceLe _ _ _ _ _) (Load.capPos i)
#print axioms scopedLe
end PackedDays
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
