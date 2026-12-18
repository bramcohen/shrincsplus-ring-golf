import Uniform2754ChainWarmProofTraceLagStride
import Uniform2754ChainWarmProofTraceLagLift
import Uniform2754ChainWarmProofTraceLagFocusEq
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



def graded (y q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook) (p : ℕ) :=
  ∑ l ∈ range (q-(count+a)+1),Lag.full q d count p l a h R F * y^l

def byDegree (y q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook) : ℕ[X] :=
  ∑ p ∈ range (q-(count+a)+1),Polynomial.C
    (graded y q d count a h R F p) * Polynomial.X^p

theorem gradedEq (x y q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook) :
    geared x y q d count a h R F = (byDegree y q d count a h R F).eval x := by
  suffices geared x y q d count a h R F = blend (q-(count+a)) x y
      (fun l p => Lag.full q d count p l a h R F) by
    rw [this,byDegree,eval_finsetSum,blend,sum_comm]
    apply sum_congr rfl
    intro p _
    rw [eval_mul,eval_C,eval_pow,eval_X,graded,sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  induction R with
  | nil => simp [geared,Lag.full,blend]
  | cons s R ih =>
    simp only [geared,Lag.full,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,blendEarly,blendMul,blendAdd]

theorem inflateGeared (b x y q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (F : Lag.PriceBook)
    (ok : geared 1 y q d count a h R F < b) :
    Lag.inflate (q-(count+a)+1) b x (geared b y q d count a h R F) =
      geared x y q d count a h R F := by
  rw [gradedEq] at ok
  unfold Lag.inflate
  rw [accumulated,gradedEq,gradedEq]
  conv => rhs; rw [byDegree,eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  change limb b ((byDegree y q d count a h R F).eval b) i * x^i = _
  rw [polynomial_limb _ _ ok,byDegree,finsetSum_coeff,sum_eq_single_of_mem i hi]
  · simp
  intro t _ hn
  simp [Ne.symm hn]

theorem focusedBeamEq (q d count a h : ℕ) (R : List (Lag.Point × ℕ)) (y b T : ℕ) :
    Lag.focusedBeam q d count a h R y b T = Lag.beam q d count a h R y b T := by
  simp only [Lag.focusedBeam,Lag.beam,focusedEarlyEq]

theorem smallGatherEq (B : WarmCore.Cube) (q d count a h k r y b x : ℕ)
    (R : List (Lag.Point × ℕ)) (ok : ∀ z ∈ R,z.1.k = k)
    (fit : Lag.focusedBeam q d count a h R y 1 1 < b)
    (bound : Lag.focusedBeam q d count a h R y b 1 < b^(q-(count+a)+1)) :
    Lag.smallGather B q d count a h R k r y b x =
      geared x y q d count a h R (Lag.packet B count r (x^(q-(count+a)+1))) := by
  rw [focusedBeamEq] at fit bound
  change geared 1 y q d count a h R (fun _ t => 1^t) < b at fit
  rw [gearedChannels _ _ _ _ _ _ _ k _ _ ok] at fit
  simp only [one_pow,one_mul] at fit
  rw [gearedChannels _ _ _ _ _ _ _ k _ _ ok,Lag.smallGather]
  simp only [focusedBeamEq,accumulated]
  apply sum_congr rfl
  intro t ht
  have hf := lt_of_le_of_lt (single_le_sum (f:=fun i => geared 1 y q d count a h R (selector i))
    (fun _ _ => Nat.zero_le _) ht) fit
  have he := beamRead _ _ _ _ _ _ _ _ _ _ ok bound _ ht
  unfold limb at he
  rw [he,inflateGeared _ _ _ _ _ _ _ _ _ _ hf,mul_comm]

#print axioms smallGatherEq
