import Uniform2754ChainRadiusProofCash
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

namespace RankPacking
open _root_.Alias29.Radix
open _root_.Alias29.CDF

def lookupCount (t : _root_.Alias29.CDF.Quad) (z : Run) :=
  if Paths.visits 8 (z.atom 1) t then Paths.countAt (Paths.packed 8) (restrictTo 8 (z.atom 1) t) else 0

theorem lookup_eq (a : Target) (x : Masks.Mask) (z : Run) :
    below a x z = lookupCount (testRank 8 a x) z := by
  have ht (i : Fin 4) : testRank 8 a x i ≤ Paths.cap 8+1 := by
    unfold testRank
    split
    · exact (Paths.bounded 8 a _).trans (Nat.le_succ _)
    exact le_rfl
  rw [lookupCount,countedSends _ _ _ ht,below]
  by_cases h : Paths.visits 8 (z.atom 1) (testRank 8 a x)
  · simp only [offerIff,h,true_and,if_true,←sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
  · simp [offerIff,h]

def fromGrid (v : Status) (A D : Prop) (t : _root_.Alias29.CDF.Quad) (z : Run) :=
  if Cohorts.gate v A D z then copies v z * lookupCount t z else 0

def gridPair (v : Status) (A D : Prop) (t : _root_.Alias29.CDF.Quad) : ℕ × ℕ :=
  (∑ z ∈ (Paired.menu v 0 8).toFinset, if Cohorts.still v z then 0 else fromGrid v A D t z,
   ∑ z ∈ (Paired.menu v 0 8).toFinset, if Cohorts.still v z then fromGrid v A D t z else 0)

theorem raw_grid (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) :
    rawPair v u A D a x = gridPair v A D (testRank 8 a x) := by
  have same : Paired.menu v u 8 = Paired.menu v 0 8 := by
    simp [Paired.menu,Reentry.starts]
  simp only [rawPair,gridPair,same,atomPrice,fromGrid,lookup_eq]

theorem widths (u w k total young : ℕ) (v : Mask) (j : ℕ) :
    rankPrice u v k total young j = rankPrice w v k total young j := by
  rw [exactRaw u,exactRaw w]
  have e : raw u k total young = raw w k total young := by
    funext x a
    simp only [raw,raw_grid]
  simp only [base,e]

abbrev Shape := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
def shapeAt (x : Masks.Mask) (a : Target) : Shape :=
  let t := testRank 8 a x
  (gridPair .centered False False t,gridPair .pending True False t,gridPair .pending True True t)

def atShape (k total young b : ℕ) (s : Shape) :=
  polynomial b s.1 ^ k * polynomial b s.2.1 ^ (total-young) * polynomial b s.2.2 ^ young

def frequency (x : Masks.Mask) (s : Shape) := (univ.filter (fun a => shapeAt x a = s)).card

theorem collapseBatch (u k total young b : ℕ) (x : Masks.Mask) (S : Finset Shape)
    (cover : ∀ a,shapeAt x a ∈ S) :
    batch u k total young b x = ∑ s ∈ S, frequency x s * atShape k total young b s := by
  rw [batch,←sum_fiberwise_of_maps_to (fun a _ => cover a :
      ∀ a ∈ univ, shapeAt x a ∈ S)]
  refine sum_congr rfl fun s _ => ?_
  rw [frequency,←smul_eq_mul,←sum_const]
  refine sum_congr rfl fun a ha => ?_
  rw [←(mem_filter.mp ha).2]
  simp only [raw_grid,atShape,shapeAt]

#print axioms collapseBatch
#print axioms widths
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
