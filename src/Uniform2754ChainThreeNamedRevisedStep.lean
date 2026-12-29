import Uniform2754ChainThreeNamedRevisedSweep
import Uniform2754ChainThreeSuffixBound
import Uniform2754ChainRepairPhysicalChartSum
import Uniform2754ChainRepairPhysicalGrouped

/-!
New module (no old counterpart). R4 of the revised named chain
(`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §3: the gain is applied per bin, before the
C and D columns are merged). `rbyStep` is `byStep` at the revised leg charges. A revised step that
pays the anonymous strips at `rcost` gives `rrecurring` for `rescale T`. This is a
partial-block quote. It is not the full `tripleRows` bound.

* `rprojected`, `rcontracted`: `projected` and `contracted` with the bin gain
  `ReturnCharge.gain`. The leg-to-bin step is `ReturnCharge.binCharge`, which needs dates
  `d ≤ 28 ∨ d = 32` (hypothesis `dd`).
* `rstripped`, `rnoLabels`: `stripped` and `noLabels` at `rcost = cost · yGain`. The bin gain is
  the strip factor of its anonymous strip (`SuffixBound.gainEq`), so it is constant on every chart
  fiber and every strip fiber, and it factors out of `chartMass` and `stripMass`.
* `rbyStep`: from `raccepts` at every date and the step inequality
  `rroll (L d) (T (d+4)) ≤ T d`, `rrecurring (rescale T)`. With `T = rrolled L`, the step
  inequality is `SuffixBound.rrolledSteps`.

Hypotheses: `dd` holds for every date of `datesFrom s` with `s ≤ 28` and `s % 4 = 0`. The others
are those of `byStep` at the revised operator, and `racceptsOf` supplies `raccepts` from the same
`Supplies` as the old route.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false
variable {n B s : ℕ}

namespace Coins.Account.Colors
open Rolling SuffixBound Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies}

/-- `projected` with the bin gain. -/
def rprojected {n : ℕ} (g q f : ℕ) (M : Policies) (T : ℕ → Table) (bs : List ℕ) :=
  ∀ d∈bs,∀ z : Lanes n,∀ U : Finset (Bin n), (∀ b∈U,b.available g q f d M z) →
    (∑ b∈U,b.normalized g d * ReturnCharge.gain g d b * T (d+4) b.P) ≤
      (scale (census z):ℚ)*T d (census z)

/-- `contracted` at the revised leg charges, through `ReturnCharge.binCharge`. -/
theorem rcontracted {bs : List ℕ} {T : ℕ → Table}
    (nonneg : ∀ d,good (T d)) (fees : rprojected (n:=n) g q f M T bs)
    (dd : ∀ d∈bs,d ≤ 28 ∨ d = 32) :
    rrecurring g q f M (rescale (n:=n) T) bs := by
  intro d hd z U use
  let W := U.image (groupOf g d)
  have good (b) (hb : b∈W) : b.available g q f d M z := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp hb
    exact ⟨u,(use u h).1,(use u h).2,rfl⟩
  refine le_trans ?_ (fees d hd z W good)
  rw [←sum_fiberwise_of_maps_to (show ∀ u∈U,groupOf g d u∈W from
    fun u hu => mem_image_of_mem _ hu)]
  apply sum_le_sum
  intro b hb
  obtain ⟨u,hu,e⟩ := mem_image.mp hb
  exact ReturnCharge.binCharge (dd d hd) (T (d+4)) (nonneg _) (fun _ m => (mem_filter.mp m).2)
    (fun _ m => (use _ (mem_filter.mp m).1).1)
    (fun _ m => (use _ (mem_filter.mp m).1).2.2.2.2.1) ⟨u,mem_filter.mpr ⟨hu,e⟩⟩

variable {z : Lanes n} {b c : Bin n} {x : Chart n} {U : Finset (Bin n)}

/-- `stripped` at the revised strip cost. -/
def rstripped {n : ℕ} (g q f : ℕ) (M : Policies) (T : ℕ → Table) (bs : List ℕ) :=
  ∀ s∈bs,∀ z : Lanes n,∀ W : Finset Anonymous,(∀ y∈W,y.live g q f s M z) →
    (∑ y∈W,rcost s y * T (s+4) y.P) ≤ T s (census z)

theorem yGainNN (s : ℕ) (y : Anonymous) : 0 ≤ yGain s y := rgainNN ..

/-- `noLabels` at the revised strip cost: the bin gain is the factor of its strip. -/
theorem rnoLabels {bs : List ℕ} {T : ℕ → Table}
    (nn : ∀ s,good (T s)) (fees : rstripped (n:=n) g q f M T bs) :
    rprojected (n:=n) g q f M T bs := by
  intro s hs z U live
  let V := U.image (chart g s)
  let W := V.image (anon z)
  have vr (x) (hx : x∈V) : x.real g q f s M z := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ⟨b,live _ hb,rfl⟩
  have wr (y) (hy : y∈W) : y.live g q f s M z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,vr _ hx,rfl⟩
  let Q := T (s+4)
  calc
    _ ≤ (scale (census z):ℚ) * (∑ x∈V,yGain s (anon z x) *
          (x.cost s*Q x.P / (census z).a.choose x.w.fresh)) := by
      rw [mul_sum,←sum_fiberwise_of_maps_to (show ∀ b∈U,chart g s b∈V from
        fun b hb => mem_image_of_mem _ hb)]
      apply sum_le_sum
      intro x hx
      obtain ⟨b,hb,e⟩ := mem_image.mp hx
      have fib : ∀ c∈U.filter (fun c => chart g s c = x),
          c.normalized g s * ReturnCharge.gain g s c * Q c.P =
            yGain s (anon z x) * (c.normalized g s * Q c.P) := by
        intro c hc
        rw [gainEq g s c z,(mem_filter.mp hc).2]
        ring
      rw [sum_congr rfl fib,←mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (chartMass (fun _ m => live _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
          ⟨b,mem_filter.mpr ⟨hb,e⟩⟩ Q (nn _)) (yGainNN s _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (fees s hs z W wr)
      rw [←sum_fiberwise_of_maps_to (show ∀ x∈V,anon z x∈W from fun x hx => mem_image_of_mem _ hx)]
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,e⟩ := mem_image.mp hy
      have fib : ∀ x'∈V.filter (fun x' => anon z x' = y),
          yGain s (anon z x') * (x'.cost s*Q x'.P / (census z).a.choose x'.w.fresh) =
            yGain s y * (x'.cost s*Q x'.P / (census z).a.choose x'.w.fresh) := by
        intro x' hx'
        rw [(mem_filter.mp hx').2]
      rw [sum_congr rfl fib,←mul_sum]
      unfold rcost
      rw [mul_comm (y.cost s) (yGain s y),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (stripMass (fun _ m => vr _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
          ⟨x,mem_filter.mpr ⟨hx,e⟩⟩ Q (nn _)) (yGainNN s y)

/-- **rbyStep**: `byStep` at the revised operator. -/
theorem rbyStep {bs : List ℕ} {T : ℕ → Table} {L : ℕ → Rolling.Step}
    (nn : ∀ d,good (T d)) (dd : ∀ d∈bs,d ≤ 28 ∨ d = 32)
    (accept : ∀ d∈bs,raccepts (n:=n) g q f d M (L d))
    (step : ∀ d∈bs,∀ a,rroll (L d) (T (d+4)) a ≤ T d a) :
    rrecurring (n:=n) g q f M (rescale T) bs := by
  refine rcontracted nn (rnoLabels nn ?_) dd
  intro d hd z W live
  exact (rcombined live (accept d hd) (nn _)).trans (step d hd _)

end Coins.Account.Colors

open Coins.Account.Colors in
#print axioms rcontracted
open Coins.Account.Colors in
#print axioms rnoLabels
open Coins.Account.Colors in
#print axioms rbyStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
