import Uniform2754ChainWarmProofTraceLagBatch
import Uniform2754ChainWarmProofTraceLagRoute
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
open Send.Shared
open WarmCore.Intake.Light
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open WarmCore.Token (accumulate)

theorem accMix (n r b : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (h : ∀ u,f u = ∑ i ∈ range r,b^i * g i u) :
    accumulate f n = ∑ i ∈ range r,b^i * accumulate (g i) n := by
  simp only [accumulated,h,mul_sum]
  rw [sum_comm]

theorem weightedMix (B : WarmCore.Cube) (q d count p lag a h r b : ℕ) (s : Lag.Point) :
    Lag.weighted q d count p lag a h (Lag.packet B count r b) s =
      ∑ i ∈ range r, b^i * Lag.weighted q d count p lag a h (Lag.lane B count i) s := by
  unfold Lag.weighted
  dsimp only
  split
  · simp only [Lag.route]
    apply accMix
    intro u
    apply accMix
    intro v
    split
    next e =>
      apply accMix
      intro z
      apply accMix
      intro w
      split
      next he =>
        simp only [Lag.packet,accumulated,sum_mul,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      next he => simp
    next e => simp
  next he => simp

def valueAt (B : WarmCore.Cube) (q d count p lag a h : ℕ) (R : List (Lag.Point × ℕ)) (i : ℕ) :=
  Lag.cost B q d (i/(count+1)+1) count p lag (i%(count+1)) a h R

theorem fullMix (B : WarmCore.Cube) (q d count p lag a h r b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.batch B q d count p lag a h R r b =
      ∑ i ∈ range r, b^i * valueAt B q d count p lag a h R i := by
  induction R with
  | nil => simp [Lag.batch,Lag.full,valueAt,Lag.cost]
  | cons z R ih =>
    simp only [Lag.batch,Lag.full,valueAt,Lag.cost,List.map_cons,List.sum_cons,mul_add,
      sum_add_distrib] at ih ⊢
    rw [ih,weightedMix,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    exact mul_left_comm ..

def costPoly (B : WarmCore.Cube) (q d count p lag a h r : ℕ) (R : List (Lag.Point × ℕ)) : ℕ[X] :=
  ∑ i ∈ range r,C (valueAt B q d count p lag a h R i) * Polynomial.X^i

theorem packetEq (B : WarmCore.Cube) (q d count p lag a h r b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.batch B q d count p lag a h R r b = (costPoly B q d count p lag a h r R).eval b := by
  rw [fullMix,costPoly,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem extractAt (B : WarmCore.Cube) (q d count p lag a h r b : ℕ) (R : List (Lag.Point × ℕ))
    (ok : Lag.batch B q d count p lag a h R r 1 < b) (i : ℕ) (hi : i < r) :
    limb b (Lag.batch B q d count p lag a h R r b) i = valueAt B q d count p lag a h R i := by
  rw [packetEq] at ok ⊢
  rw [polynomial_limb _ _ ok,costPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  intro k _ hk
  simp [coeff_C_mul_X_pow,hk,Ne.symm hk]

#print axioms extractAt
