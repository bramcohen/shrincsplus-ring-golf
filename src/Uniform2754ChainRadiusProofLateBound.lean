import Uniform2754ChainRadiusProofLateRank
import Uniform2754ChainRadiusProofLateTable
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

open Pilot RankPacking _root_.Uniform2754Radius

def maskAt (s : ℕ) : Mask := masksEquiv.symm (Uniform2754Radius.bits s)
def indexOf (v : Mask) : ℕ :=
  (if 0 ∈ v then 1 else 0)+(if 1 ∈ v then 2 else 0)+
  (if 2 ∈ v then 4 else 0)+(if 3 ∈ v then 8 else 0)
theorem indexLow (v : Mask) : indexOf v < 16 := by
  unfold indexOf; split_ifs <;> decide
theorem memAt (s : ℕ) (i : Fin 4) : i ∈ maskAt s ↔ Uniform2754Radius.bits s i = true := by
  simp [maskAt,masksEquiv]
theorem rebuild (v : Mask) : maskAt (indexOf v)=v := by
  ext i
  rw [memAt]
  unfold indexOf
  split_ifs <;> fin_cases i <;> simp_all [Uniform2754Radius.bits] <;> decide +kernel
theorem indexAt (s : ℕ) (hs : s<16) : indexOf (maskAt s) = s := by
  unfold indexOf
  simp_rw [memAt]
  interval_cases s <;> decide +kernel

theorem lateMask (s : ℕ) : slots (fun i => i ∈ maskAt s) =
    [0,1,2,3].filter (Uniform2754Radius.bits s) := by
  unfold slots
  simp_rw [memAt]
  simp

theorem rowTwo (u : ℕ) (v : Mask) :
    priceRow u 0 {0} startG choiceR v 0 * 2^180 =
      rankPrice u v 1 0 0 0 * (max 0 (value 0 (slots (fun i => i ∈ v))) * 2^180) +
      rankPrice u v 1 0 0 1 * (max 0 (value 1 (slots (fun i => i ∈ v))) * 2^180) := by
  have eq := reachedDot (m:={0}) u v dom
    (emptyReached (tenFrequency 0 startG choiceR) ten) (by exact Nat.zero_lt_succ 25)
  change priceRow u 0 {0} startG choiceR v 0 =
    ∑ j ∈ range 4, rankPrice u v (Cohorts.live afterT).card 0 0 j *
      menuPrice 0 {0} startG choiceR v 0 j at eq
  have off (j : ℕ) (hj : 1 < j) : rankPrice u v 1 0 0 j = 0 := by
    rw [rankPriceExact]
    have e (a : Target) (x : Masks.Mask) : Assignment.coeff (rankFactors u a x 1 0 0) j = 0 :=
      Assignment.vanished _ _ (by simpa [rankFactors] using hj)
    simp [e,avg]
  rw [eq,live_eq]
  norm_num [sum_range_succ,off 2 (by decide),off 3 (by decide),menuEq]
  ring

theorem feeBound (u s a b x y z : ℕ) (ds : List (Fin 4))
    (r : rootCalc s 0 = (a:ℤ) ∧ rootCalc s 1 = (b:ℤ))
    (e : [0,1,2,3].filter (Uniform2754Radius.bits s) = ds)
    (fee : max 0 (value 0 ds) * 2^180 ≤ (x:ℚ) ∧ max 0 (value 1 ds) * 2^180 ≤ (y:ℚ))
    (ok : a*x+(b-a)*y ≤ z*1049760000) :
    priceRow u 0 {0} startG choiceR (maskAt s) 0 * 2^180 ≤ (z:ℚ) := by
  let v := maskAt s
  have A := rootEq u 0 (maskAt s)
  have B := rootEq u 1 (maskAt s)
  have zero : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  have size : Fintype.card Target = 2025 := by rw [Fintype.card_fin];rfl
  have eq : masksEquiv (maskAt s) = Uniform2754Radius.bits s := masksEquiv.apply_symm_apply _
  unfold rootCalc at r
  rw [eq,zero,r.1] at A
  rw [eq,zero,r.2] at B
  norm_num [rankDen,size] at A B
  have nn := (reachedRanks u (maskAt s) dom (emptyReached (tenFrequency 0 startG choiceR) ten)
    (fun _ => 0)).2
  change ∀ j, 0 ≤ rankPrice u (maskAt s) (Cohorts.live afterT).card 0 0 j at nn
  rw [live_eq] at nn
  have f : rankPrice u (maskAt s) 1 0 0 0 = (a:ℚ)/1049760000 := by linarith
  have g : rankPrice u (maskAt s) 1 0 0 1 = ((b:ℚ)-a)/1049760000 := by linarith
  have hab : a ≤ b := by
    have h := nn 1
    rw [g] at h
    exact_mod_cast (show (a:ℚ) ≤ b by linarith)
  rw [rowTwo,lateMask,e]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left fee.1 (nn 0))
    (mul_le_mul_of_nonneg_left fee.2 (nn 1))) ?_
  rw [f,g]
  have cert := (Nat.cast_le (α:=ℚ)).mpr ok
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,Nat.cast_mul,Nat.cast_ofNat] at cert
  linarith

#print axioms feeBound

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
