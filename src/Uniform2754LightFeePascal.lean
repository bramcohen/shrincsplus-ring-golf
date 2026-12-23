import Uniform2754LightGroupFees
import Uniform2754LightSleepyPascal

/-! UNTESTED. The caller only certifies entries c+i ≤ q of the bare
table. Two finite loops compute the sleep factor at every used index. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

def pascal (B : ℕ → ℕ → ℕ) (c n k j : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun a =>
    let first := k.choose a * 2048^(k-a) * 8^a
    _root_.Uniform2754.LightCost.sumTo (fun b => first * ((n-k).choose b * 2048^(n-k-b)) * B c (j+a+b))
      (n-k+1)) (k+1)

def ofBare (rank : ℕ → ℕ → ℕ) (group : ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ) : FeeArrays :=
  ⟨rank, group, pascal B⟩

theorem pascal_eq (q : ℕ) (B : ℕ → ℕ → ℕ)
    (bound : ∀ c < 6, ∀ i ≤ q-c, B c i = bare c i)
    (c n k j : ℕ) (hc : c < 6) (hn : n ≤ q-c) (hk : k ≤ n) (hj : j ≤ q-c-n) :
    pascal B c n k j = sleepy (bare c) n k j := by
  rw [SleepyPascal.sleepy_pascal_of_le (bare c) hk j]
  simp only [pascal, lightSumTo_eq]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_range] at ha hb
  rw [bound c hc (j+a+b) (by omega)]

theorem valid_ofBare {q : ℕ} {d : Fin 4} {m : Mask} {r b s p y D : ℕ}
    (rank : ℕ → ℕ → ℕ) (group : ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (hr : ∀ v < 16, ∀ c ≤ s+p, rank v c = directRank (2^500) s (LightMaskList.maskOf v) p y c)
    (hg : ∀ v < 16, ∀ a ≤ q-s-b, ∀ j ≤ D+a,
      group v j a = if r = 0 then integerGroup q d b (laneLimit q (s+p)) m (LightMaskList.maskOf v) D j a
        else integerGroupG r q d b (laneLimit q (s+p)) m (LightMaskList.maskOf v) D j a)
    (hb : ∀ c < 6, ∀ i ≤ q-c, B c i = bare c i) :
    (ofBare rank group B).Valid q d m r b s p y D := by
  refine ⟨hr, hg, ?_⟩
  intro c hc n hn k hk j hj
  exact pascal_eq q B hb c n k j (by omega) hn hk hj

#print axioms valid_ofBare
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
