import Uniform2754ChainWarmProofTraceSleepTable
import Uniform2754ChainWarmProofTraceSleepFold
import Uniform2754ChainWarmProofTraceEndUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (denominator denominator_pos)
open PhysicalSum.ChainRim.Temperature (atRates)

def rounded (Q l m t c j : ℕ) :=
  (tabulate l m t c j 1).getD 0 0 * 2048^(Q-(l+m+t))

theorem roundedEq (Q l m t c j : ℕ) (h : l+m+t ≤ Q) :
    atRates l m t c j = (rounded Q l m t c j:ℚ) / denom Q 0 0 := by
  rw [lookup]
  have hn : 0 < (denominator 0:ℚ) := by exact_mod_cast denominator_pos 0
  simp only [rounded,denom, Nat.add_zero]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [show (2048:ℚ)^Q = 2048^(l+m+t) * 2048^(Q-(l+m+t)) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring

def reserve (e : Ticket) (q s p y i c : ℕ) :=
  let N := q-(e.count+e.arrivals)
  let R := e.count-e.follow
  let k := q-c-N+e.recent-i-s
  let t := q-c-(N+R)
  rounded (q+e.recent) (q-c-(p+s)-k) (k-min k t) (min k t) c y

theorem reserveEq (e : Ticket) (q s p y i c : ℕ) :
    standby e q s p y i c = (reserve e q s p y i c:ℚ) / denom (q+e.recent) 0 0 := by
  unfold standby delayed reserve
  dsimp only
  apply roundedEq
  omega

def paidNat (e : Ticket) (B : WarmCore.Cube) (v : Mask) (c : ℕ) :=
  ∑ k ∈ (range (e.follow+e.arrivals+1)).filter (fun k => min 6 k = c),
    Narrow.Carry.finalCeiling B (e.follow+e.arrivals) e.arrivals e.late k (maskSlot v)

theorem paidEq (e : Ticket) (B : WarmCore.Cube) (v : Mask) (c : ℕ) :
    paid e (Send.endPrice B) v c = (paidNat e B v c:ℚ) / ((2^500:ℕ):ℚ) := by
  simp only [paid,Send.endPrice,paidNat,Nat.cast_sum,sum_div]

def totalNat (e : Ticket) (q : ℕ) (B : WarmCore.Cube) (v : Mask) (s p y : ℕ) :=
  (p.factorial*(e.count-e.follow).descFactorial s) *
    ∑ i ∈ range (size (recent e.recent e.special)+1),
      ages e q p i * ∑ c ∈ range 7, paidNat e B v c * reserve e q s p y i c

def divisor (e : Ticket) (q p : ℕ) :=
  (2048:ℚ)^p * ((2^500:ℕ):ℚ) * denom (q+e.recent) 0 0

theorem totalEq (e : Ticket) (q : ℕ) (B : WarmCore.Cube) (v : Mask) (s p y : ℕ) :
    folded e q (Send.endPrice B) v s p y = (totalNat e q B v s p y:ℚ)/divisor e q p := by
  simp only [folded,constant,paidEq,reserveEq,totalNat,divisor,Nat.cast_mul,Nat.cast_sum,mul_sum,sum_div]
  iterate 2
    apply sum_congr rfl
    intro _ _
  ring

#print axioms totalEq
