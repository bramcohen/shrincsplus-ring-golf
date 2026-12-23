import Uniform2754LightBareStrip
import Uniform2754LightFeePascal
import Uniform2754LightGroupKeys
import Uniform2754LightFeeBank

/-! UNTESTED. The group pretable omits s, p and y. The rank pretable
omits q, d, b, k and D. The sleep slot needs no external certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

/-- Indices s v p y c. -/
abbrev RankRows := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

/-- Indices d k b v limit D j a at fixed load and inclusion flag. -/
abbrev GroupRows := Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def assemble (q : ℕ) (R : RankRows) (G : GroupRows) : Bank :=
  fun d b s k p y D =>
    ofBare (fun v => R s v p y)
      (fun v => G d k b v (indexLimit v (laneLimit q (s+p))) D) (feeBare q)

theorem certified_assemble (q : ℕ) (inc : Bool) (R : RankRows) (G : GroupRows)
    (hr : ∀ s v p y, v < 16 → p ≤ 25 → y ≤ p → s+p ≤ q → ∀ c ≤ s+p,
      R s v p y c = directRank (2^500) s (LightMaskList.maskOf v) p y c)
    (hg : ∀ (d : Fin 4) k b v lim, k < 16 → d ∈ LightMaskList.maskOf k →
      b ≤ q → v < 16 → keyAllowed q (LightMaskList.maskOf v) lim →
      ∀ D j a, D ≤ b → a ≤ q-b → j ≤ D+a →
      let m := LightMaskList.maskOf k
      let w := LightMaskList.maskOf v
      let r := (Partial.due inc d m).card
      G d k b v lim D j a =
        if r = 0 then integerGroup q d b lim m w D j a else integerGroupG r q d b lim m w D j a) :
    Certified (assemble q R G) q inc := by
  intro d b s hs k hk hd p y D hp hy fit
  have sp : s+p ≤ q := by omega
  unfold assemble
  refine valid_ofBare _ _ _ (fun v hv => hr s v p y hv hp hy sp) ?_ (feeBare_eq q)
  intro v hv a ha j hj
  have key : keyAllowed q (LightMaskList.maskOf v) (indexLimit v (laneLimit q (s+p))) := by
    rw [indexLimit_eq v _ hv]
    exact keyAllowed_lane q (s+p) _ sp
  exact (hg d k b v _ hk hd (by omega) hv key D j a (by omega) (by omega) hj).trans
    (index_group_eq _ q d b (laneLimit q (s+p)) _ v D j a hv)

#print axioms certified_assemble
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
