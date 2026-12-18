import Uniform2754ChainWarmProofTraceLight
import Uniform2754ChainWarmProofTraceChainTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

namespace LeanBridge

def binding (D : Books) (u q early late : ℕ) : Light.Setup :=
  ⟨u,q,early,late,curve D u 5,D.m⟩

theorem age (u n : ℕ) (hu : Width u) (hn : n<6) :
    Light.Setup.age u n = (denom u (index (5-n)),numer u (index (5-n))) := by
  rcases hu with rfl|rfl|rfl <;> interval_cases n <;> decide +kernel

theorem stage (D : Books) (u q e t n : ℕ) (hn : n<6) :
    (binding D u q e t).stage n = curve D u (5-n) := by
  interval_cases n <;> rfl

theorem rank (D : Books) (u q e t n : ℕ) (hu : Width u) (hn : n<6) (w : Occupancy) :
    (binding D u q e t).rank n w = panelPrice D u q n w := by
  simp only [Light.Setup.rank,stage D u q e t n hn]
  rw [show (binding D u q e t).u=u by rfl,age u n hu hn]
  rfl

theorem state (D : Books) (u q e t n : ℕ) (hu : Width u) (hn : n≤6) :
    (binding D u q e t).state n = slim D u q e t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Light.Setup.state,slim,ih (by omega),rank _ _ _ _ _ _ hu (by omega)]
    rfl

theorem peak (f : ℕ → ℕ) (n : ℕ) : Light.peakN f n = Fallback.peakN f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Light.peakN,Fallback.peakN,ih]

theorem top (V : WarmCore.Cube) (l n j : ℕ) :
    Light.top V l n j = Fallback.top (Fallback.fromBook V) l n j := by
  simp [Light.top,Fallback.top,peak,Fallback.fromBook,Narrow.Carry.ceiling]

theorem add (f : ℕ → ℕ) (n : ℕ) : Light.addN f n = Fallback.addN f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Light.addN,Fallback.addN,ih]

theorem comb (n k : ℕ) : Light.chooseN n k = Fallback.chooseN n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Light.chooseN,Fallback.chooseN,ih]

theorem transferEq (q : ℕ) (V : WarmCore.Cube) (w : Occupancy) (old : ℕ → ℕ) (k : ℕ) :
    Light.transfer q V w old k = transfer q (Fallback.fromBook V) w old k := by
  simp only [Light.transfer,Light.projection,Light.spill,Light.share,add,comb,top]
  rfl

theorem old (D : Books) (u q e t n : ℕ) (hu : Width u) (hn : n≤6) :
    (binding D u q e t).old n = fallback D u q (slim D u q e t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    have ht : n<6 := by omega
    simp only [Light.Setup.old,ih (by omega),state D u q e t n hu (by omega),
      state D u q e t (n+1) hu hn,rank D u q e t n hu ht,stage D u q e t n ht,transferEq]
    rfl

theorem paid (D : Books) (u q e t : ℕ) (hu : Width u) (hq : q≤28)
    (ok : (List.range 6).all (binding D u q e t).test = true) :
    let z := binding D u q e t
    let S := Fast.run (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t)) 6
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (z.state 6) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ z.old 6 k) := by
  intro z S
  unfold z
  rw [old _ _ _ _ _ _ hu (by decide),state _ _ _ _ _ _ hu (by decide)]
  refine allRows D u q e t hu hq ?_ 6 (by decide)
  intro n hn
  have h := List.all_eq_true.mp ok n (List.mem_range.mpr hn)
  simp only [Light.Setup.test,stage D u q e t n hn,state D u q e t n hu (by omega)] at h
  rw [show (binding D u q e t).u=u by rfl,age u n hu hn] at h
  exact h

#print axioms paid
