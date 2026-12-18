import Uniform2754ChainRadiusProofRank
import Uniform2754OrdinaryHistoryProbePickAdjDot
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

open Signed

def linearPair (v : Status) (u b : ℕ) (W : Run → ℚ) : ℚ × ℚ :=
  (∑ r ∈ (Paired.menu v u b).toFinset, if Cohorts.still v r then 0 else W r,
   ∑ r ∈ (Paired.menu v u b).toFinset, if Cohorts.still v r then W r else 0)

def linearTerm (a : ℚ × ℚ) := C8 a.1 + C8 a.2 * tagD8

theorem term_eq (v : Status) (u b : ℕ) (W : Run → ℚ) :
    linearTerm (linearPair v u b W) = Cohorts.line v u b W := by
  simp only [linearTerm,linearPair,map_sum,sum_mul,←sum_add_distrib,Cohorts.line]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp

def series (L : List (ℚ × ℚ)) := (L.map linearTerm).prod

theorem seriesMix (L : List (ℚ × ℚ)) (F : ℕ → ℚ) (x : ℚ) (j : ℕ) :
    evaluateLine F (C8 x * tagD8^j * series L) = x * mix L F j := by
  induction L generalizing x j with
  | nil => simp [series,Signed.mix,oneEvaluate]
  | cons a L ih =>
    have e : C8 x * tagD8^j * series (a::L) =
        C8 (x*a.1) * tagD8^j * series L + C8 (x*a.2) * tagD8^(j+1) * series L := by
      rw [show series (a::L) = linearTerm a * series L by simp [series],linearTerm,
        map_mul,map_mul,pow_succ]
      ring
    rw [e,map_add,ih,ih,Signed.mix]
    ring

theorem seriesCoeff (L : List (ℚ × ℚ)) (j : ℕ) :
    evaluateLine (fun i => if i=j then 1 else 0) (series L) = Assignment.coeff L j := by
  have e := seriesMix L (fun i => if i=j then 1 else 0) 1 0
  simp only [map_one,pow_zero,one_mul,mixDot,dot,zero_add,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_range] at e
  rw [e]
  split
  · rfl
  · exact (vanished _ _ (by omega)).symm

def rankFactors (u : ℕ) (a : Fin (radix (8 : Fin 11).val)) (x : Masks.Mask)
    (k total young : ℕ) :=
  List.replicate k (linearPair .centered u 8 (lineWeight .centered False False 1 8 a x)) ++
  List.replicate (total-young) (linearPair .pending u 8 (lineWeight .pending True False 1 8 a x)) ++
  List.replicate young (linearPair .pending u 8 (lineWeight .pending True True 1 8 a x))

theorem rankFactorsEq (u : ℕ) (a : Fin (radix (8 : Fin 11).val)) (x : Masks.Mask)
    (k total young : ℕ) :
    series (rankFactors u a x k total young) = powers u 8 1 a x k total young := by
  simp only [series,rankFactors,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,term_eq]
  rfl

theorem rankPriceExact (u : ℕ) (v : Mask) (k total young j : ℕ) :
    rankPrice u v k total young j =
      avg (fun a => ∑ x : Masks.Mask,orientation v x *
        Assignment.coeff (rankFactors u a x k total young) j) := by
  unfold rankPrice evalPowers
  simp_rw [←rankFactorsEq,seriesCoeff]

#print axioms rankPriceExact
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
