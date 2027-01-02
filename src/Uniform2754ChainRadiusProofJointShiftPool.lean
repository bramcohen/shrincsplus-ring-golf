import Uniform2754ChainRadiusProofJointOwnerWidths22
import Uniform2754ChainRadiusProofJointShiftLite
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
section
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

theorem ownerSum (b A : ℕ) (freq : Code → ℕ) (I : Finset Mask)
    (V : Mask → ℕ) (F : Mask → OwnerFee) :
    (∑ m ∈ I,V m * ownerPrice b A freq (F m)) =
      ownerPrice b A freq (fun p t a D k => ∑ m ∈ I,V m * F m p t a D k) := by
  simp only [ownerPrice,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

def rateMask (V : Mask → ℕ) (D : ℕ) :=
  ∑ m ∈ Paired.Duty.selected 0 false false, V m * dScale D m
def pooledWord (V : Mask → ℕ) (W : FullGrid) (b s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else
    W b s p D (if bit then t else t-1) (A-t-k) * rateMask V D

theorem gridMerge (W : FullGrid) (freq : Code → ℕ) (s : ℕ) (V : Mask → ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,V m * ownedCell W freq m s) =
      let b := mass freq (fun _ => 1)
      let A := mass freq (fun c => c.2.2.2)
      if s+b ≤ 22 then ownerPrice b A freq (pooledWord V W b s A) else 0 := by
  simp only [ownedCell]
  split
  · rename_i h
    try simp only [if_pos h]
    rw [ownerSum _ _ _ _ _ (fun m => gridWord W m _ s _)]
    refine congrArg (ownerPrice _ _ _) ?_
    funext p t bit D k
    simp only [pooledWord,gridWord,rateMask]
    split
    · simp
    rw [mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _
  rename_i h
  simp [h]

def mergedBill (W : FullGrid) (freq : Code → ℕ) (u k : ℕ) (L : Bool → ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  ∑ s ∈ range (populationSize k L+1), if s+b ≤ 22 then
    ownerPrice b A freq (pooledWord (fun m =>
      unitCoeff u 7 k L ∅ true m s + unitCoeff u 7 k L ∅ false m s) W b s A)
    else 0

theorem mergeAll (W : FullGrid) (freq : Code → ℕ) (u k : ℕ) (L : Bool → ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false, ∑ s ∈ range (populationSize k L+1),
      (unitCoeff u 7 k L ∅ true m s + unitCoeff u 7 k L ∅ false m s) * ownedCell W freq m s) =
        mergedBill W freq u k L := by
  rw [sum_comm]
  exact sum_congr rfl fun s _ => gridMerge W freq s _
#print axioms mergeAll
end Joint
end LatePair
end Duty
end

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
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

def basisWeight (u k : ℕ) (L : Bool → ℕ) (l m : Mask) (s : ℕ) :=
  (if l.Nonempty then 1 else 4) * (unitCoeff u 7 k L l true m s + unitCoeff u 7 k L l false m s)

theorem basisPrice (u k : ℕ) (L : Bool → ℕ) (l m : Mask) (F : ℕ → ℕ) (R : ℕ) :
    endTicket u k L l m (fun _ s => (F s:ℚ)/R) =
      ((∑ s ∈ range (populationSize k L+1), basisWeight u k L l m s * F s:ℕ):ℚ) /
        (8 * commonUnit 7 k L * R) := by
  by_cases h : l.Nonempty
  · simp only [endTicket,Paired.resolve,h,if_true,Paired.unitEq,Nat.cast_sum,Nat.cast_mul,
      basisWeight,Nat.cast_add,Nat.cast_one,sum_div,←sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    ring
  simp only [endTicket,Paired.resolve,h,if_false,Paired.unitEq,Nat.cast_sum,Nat.cast_mul,
    basisWeight,Nat.cast_add,Nat.cast_ofNat,sum_div,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  ring

def eligibleWeight (u k : ℕ) (L : Bool → ℕ) (n b c s : ℕ) (l m : Mask) :=
  let f := l.card
  if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then basisWeight u k L l m s else 0

def cellPrice (R n : ℕ) (d : Fin 4) (inc : Bool) (c : ℕ) (freq : Code → ℕ)
    (m : Mask) (s : ℕ) :=
  let f := (Partial.due inc d m).card
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun z => z.2.2.2)
  if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
    ownerPrice b A freq (chosenFees R n d m f b s A) else 0

theorem cellEq (R n : ℕ) (d : Fin 4) (inc fst : Bool) (c : ℕ) (freq : Code → ℕ)
    (i : Fin 3) (m : Mask) :
    bookQuote R (oneBook R) i n d inc fst c freq m =
      (fun _ s => (cellPrice R n d inc c freq m s:ℚ)/R) := by
  funext a s
  rw [oneQuote]
  simp only [cellPrice,tariffPrice]
  split <;> simp

def pooled (R u k : ℕ) (L : Bool → ℕ) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (c : ℕ) (freq : Code → ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun z => z.2.2.2)
  ∑ s ∈ range (populationSize k L+1), ownerPrice b A freq (fun p t a D j =>
    ∑ m ∈ Paired.Duty.selected d inc fst,
      let l := Partial.due inc d m
      eligibleWeight u k L n b c s l m * chosenFees R n d m l.card b s A p t a D j)

theorem pooledEq (R u k : ℕ) (L : Bool → ℕ) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (c : ℕ) (freq : Code → ℕ) (i : Fin 3) :
    billEnd u k L d inc fst (bookQuote R (oneBook R) i n d inc fst c freq) =
      (pooled R u k L n d inc fst c freq:ℚ)/(8 * commonUnit 7 k L * R) := by
  unfold billEnd
  simp only [cellEq,basisPrice,←sum_div,←Nat.cast_sum]
  congr 2
  rw [sum_comm]
  unfold pooled
  refine sum_congr rfl fun s _ => ?_
  rw [←ownerSum _ _ _ _ (fun m => eligibleWeight u k L n _ c s (Partial.due inc d m) m)
    (fun m => chosenFees R n d m (Partial.due inc d m).card _ s _)]
  refine sum_congr rfl fun m _ => ?_
  simp only [cellPrice,eligibleWeight]
  split <;> simp

#print axioms pooledEq
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
