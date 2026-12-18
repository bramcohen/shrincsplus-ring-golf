import Uniform2754ChainRadiusProofDiscard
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

namespace Sparse

set_option maxHeartbeats 300000
variable (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)

def single (ticks : Mask → ℕ) (v : Mask) (x : Summary8) :=
  if x.1 .count = 0 then ticks v else 0

theorem sumCodes (freq : Code → ℕ) (cs : List Code) (ticks : Mask → ℕ) :
    ∑ v, codesBill freq cs (single ticks v) = ∑ v, ticks v :=
  sum_congr rfl fun v _ => Pilot.codesSupported freq cs (ticks v)

theorem totalCodes (freq : Code → ℕ) (ticks : Mask → ℕ) :
    forwardingTotal freq (single ticks) = ∑ v, ticks v :=
  sumCodes freq ten ticks

include dom h k hm in
theorem totalPair {scale : ℕ} (hs : 0 < scale) (ticks : Mask → ℕ)
    (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ 2)
    (price : ∀ v, priceRow u d m g r v 0 * scale ≤ (ticks v : ℚ)) :
    total8 T u (radiusPrice d m g r) ≤ (∑ v, ticks v : ℕ) / (scale:ℚ) := by
  suffices ∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
        priceRow u d m g r v x * scale ≤ (single ticks v x : ℚ) by
    have h0 := integerBound (d:=d) (m:=m) (r:=r) u dom scale hs (single ticks) this
    exact le_trans h0 (le_of_eq (congrArg (fun y : ℕ => (y:ℚ) / scale)
      (totalCodes (tenFrequency d g r) ticks)))
  intro v x hx _
  by_cases z : x.1 .count = 0
  · have eq := (Pilot.countShared hx).2 z
    subst x
    simpa only [single,Prod.fst_zero,Pi.zero_apply,if_true] using price v
  rw [discard (m:=m) u v dom hx h k hm (by omega),zero_mul]
  positivity

include dom h k hm in
theorem totalEmpty (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ 1) :
    total8 T u (radiusPrice d m g r) = 0 := by
  have zeroReach (cs : List Code) : Reached (tenFrequency d g r) cs 0 := by
    induction cs with
    | nil => exact .zero
    | cons c cs ih =>
      simpa using Reached.add (c:=c) (k:=0) (mem_range.mpr (by omega)) ih
  have bound := totalPair (d:=d) (m:=m) u dom h k hm (scale:=1) (by decide)
    (fun _ => 0) (by omega) (fun v => by
      rw [discard (m:=m) u v dom (zeroReach ten) h k hm (by omega)]
      simp)
  simp only [sum_const_zero,Nat.cast_zero,zero_div] at bound
  exact le_antisymm bound (total8Nonneg u (radiusPrice d m g r))

#print axioms totalEmpty
end Sparse
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
