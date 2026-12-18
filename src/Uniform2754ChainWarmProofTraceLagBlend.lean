import Uniform2754ChainWarmProofTraceLagPowerEq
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
open WarmCore.Token (accumulate)

def blend (N x y : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ l ∈ range (N+1), ∑ p ∈ range (N+1),f l p * (x^p*y^l)

theorem blendZero (N x y : ℕ) : blend N x y (fun _ _ => 0) = 0 := by simp [blend]

theorem blendMul (N x y w : ℕ) (f : ℕ → ℕ → ℕ) :
    w * blend N x y f = blend N x y (fun l p => w * f l p) := by
  simp only [blend,mul_sum,mul_assoc]

theorem blendAdd (N x y : ℕ) (f g : ℕ → ℕ → ℕ) :
    blend N x y f + blend N x y g = blend N x y (fun l p => f l p + g l p) := by
  simp only [blend,add_mul,sum_add_distrib]

theorem blendAcc (N x y n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ u,f u = blend N x y (fun l p => g l p u)) :
    accumulate f n = blend N x y (fun l p => accumulate (g l p) n) := by
  induction n with
  | zero => simp [blend,accumulate]
  | succ n ih => simp only [accumulate,ih,h,blendAdd]

theorem blendRoute (N x y a b A B r n : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ t u c z,f t u c z = blend N x y (fun l p => g l p t u c z)) :
    Lag.route a b A B r n f = blend N x y (fun l p => Lag.route a b A B r n (g l p)) := by
  unfold Lag.route
  apply blendAcc
  intro u
  apply blendAcc
  intro v
  split
  · apply blendAcc
    intro z
    apply blendAcc
    intro w
    split
    · rw [h,blendMul]
    exact (blendZero ..).symm
  exact (blendZero ..).symm

theorem blendLate (x y q count i g c F G C a h d : ℕ) :
    Lag.latePack x y q count i g c F G C a h d =
      blend (q-(count+a)) x y (fun l p => Lag.late q count i g c F G C p l a h d) := by
  unfold Lag.latePack Lag.late
  apply blendRoute
  intro t u b z
  split
  · dsimp only
    split
    next e =>
      rw [fingerprintEq _ _ _ _ _ _ _ e.1 e.2 (min_le_left _ _) (min_le_left _ _)]
      simp only [Lag.expanded,accumulated,blend]
    simp only [Lag.expanded,accumulated,blend]
  exact (blendZero ..).symm

theorem blendEarly (x y q d count a h : ℕ) (B : Lag.PriceBook) (s : Lag.Point) :
    Lag.earlyPack x y q d count a h B s =
      blend (q-(count+a)) x y (fun l p => Lag.weighted q d count p l a h B s) := by
  unfold Lag.earlyPack Lag.weighted
  dsimp only
  split
  · apply blendRoute
    intro t u b z
    rw [blendLate,blendMul]
  exact (blendZero ..).symm

theorem blendBundle (B : WarmCore.Cube) (q d count a h r b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.bundle B q d count a h R r b = blend (q-(count+a)) (b^r) ((b^r)^(q-(count+a)+1))
      (fun l p => Lag.batch B q d count p l a h R r b) := by
  induction R with
  | nil => simp [Lag.bundle,Lag.batch,Lag.full,blend]
  | cons s R ih =>
    simp only [Lag.bundle,Lag.batch,Lag.full,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,blendEarly,blendMul,blendAdd]

#print axioms blendBundle
