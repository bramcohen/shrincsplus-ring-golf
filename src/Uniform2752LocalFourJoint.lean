import Uniform2752LocalFourPure
import Uniform2752LocalFourDirect
import Uniform2754ChainRimWarmLibrary
import Uniform2754ChainRimWarmShared
import Uniform2754ChainRimWarmMasks

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, the endpoint. `GuideCheck1` is `GuideCheck` with the second bound's tariff
`Tariffs1`. `jointValid1` is `jointValid` for it: the shared joint table `joint W n d` prices every
direct row of the second bound, with the idle quote `quotedAt` in place of `activated`, so no
`Current` is used. `plainChecks_localFour` states `PlainChecks` for `localFour` at that table
(`limitedRow ≤ C ≤ C1`), and `plainChecks_localFour_shared` is the case `W = sharedRaw.expand`.
`fourCheck_joint` is the `FourCheck` hypothesis of `fourPricesLocal` at the joint table. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.Offset
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H]

def GuideCheck1 (choose : Guide) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (j : Band) (Y : WordPrice) :=
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ first d,∀ r ∈ Wide.available u 7 g,
    0 < transition g u 7 m r → activations g r < 26 →
    ∀ z ∈ Wide.available u 8 (moved 7 g r),activations (moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (moved 7 g r x) (z x)) →
      tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j →
      Tariffs1 u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v))

theorem plainChecks_localFour (choose : Guide) {i : Fin 3} {n : ℕ} {d : Fin 4} {j : Band}
    {Y : WordPrice} (cert : GuideCheck1 choose i n d j Y) :
    PlainChecks (Event.width i) 26 d (localFour choose i n d) j Y := by
  intro a g h m hm r hr e l z hz v w t
  unfold limitedRow
  exact (min_le_left ..).trans ((min_le_right ..).trans (tariffRow1 (cert a g h m hm r hr e l z hz v w t)))

theorem fourCheck_of_guide1 (choose : Guide) {i : Fin 3} {n : ℕ} {d : Fin 4} {j : Band}
    {Y : WordPrice} (cert : GuideCheck1 choose i n d j Y) : FourCheck choose i n d j Y :=
  fun a g h m hm r hr e l z hz v w t => Or.inr (cert a g h m hm r hr e l z hz v w t)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.Offset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Polynomial ChainRim.PackedRow

set_option maxHeartbeats 700000 in
theorem jointValid1 (W : Library) (ready : W.Ready) :
    ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.GuideCheck1 ChainRim.guide i n d j (joint W n d) := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨P,hP⟩ := Adjusted.toTerminal (d:=d) well hr hz pay
  rw [Fintype.card_fin] at hP
  refine Temperature.tariffsFromRun1 (fun j => quotedAt well hr j) P hu well.ready (by simpa using hi) (w:=2)
    (fun _ hx => directSlot well hr hz hx hu) ?_
  change Temperature.Check n d m (program n d) (fun v =>
     Bands.Cohorts.Offset.profile z (Cohorts.moved 7 g r)
       (Bands.Cohorts.Offset.lookup g r m (joint W n d) v)) (PackedRow.physical P n 2)
  rw [hP]
  have total : (detail 7 g).base.lit + Bands.activations g r ≤ n := by
    change (Cohorts.live g).card + Bands.activations g r ≤ n
    rw [←onCard hr]
    simpa using card_le_univ (univ.filter fun j => r j ≠ .dark)
  let eight := detail 8 (Cohorts.moved 7 g r)
  have last : eight.base.lit + Bands.activations (Cohorts.moved 7 g r) z ≤ n := by
    change (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z ≤ n
    have z8 := onCard hz
    rw [show (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z = _ from z8.symm]
    simpa using card_le_univ (univ.filter fun j => z j ≠ .dark)
  intro v
  have bound := jointCell W ready lo hi d hm v (detail 7 g) eight (Bands.activations g r)
    (Bands.activations (Cohorts.moved 7 g r) z)
    (Cohorts.live (Cohorts.moved 8 (Cohorts.moved 7 g r) z)).card
    (Cohorts.late 8 (Cohorts.moved 7 g r) z) (Cohorts.hits 8 (Cohorts.moved 7 g r) z)
    (Cohorts.Offset.used 7 g r) (Cohorts.Offset.spent 7 g r)
    (Cohorts.Offset.used 8 (Cohorts.moved 7 g r) z)
    (Cohorts.Offset.spent 8 (Cohorts.moved 7 g r) z)
    total last
  unfold eight at bound
  rw [nextMarks well hr 7 rfl m tr.ne'] at bound
  rw [nextMarks well hr 7 rfl m tr.ne']
  exact bound.trans (le_max_right ..)


theorem plainChecks_localFour_joint (W : Library) (ready : W.Ready) :
    ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.PlainChecks (Event.width i) 26 d (localFour ChainRim.guide i n d) j (joint W n d) :=
  fun j hj i n lo hi d => Cohorts.Offset.plainChecks_localFour _ (jointValid1 W ready j hj i n lo hi d)

theorem plainChecks_localFour_shared :
    ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.PlainChecks (Event.width i) 26 d (localFour ChainRim.guide i n d) j
      (joint PackedRow.MenuDP.sharedRaw.expand n d) :=
  plainChecks_localFour_joint PackedRow.MenuDP.sharedRaw.expand PackedRow.MenuDP.sharedReady

theorem fourCheck_joint (W : Library) (ready : W.Ready) :
    ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
    Cohorts.Offset.FourCheck ChainRim.guide i n d j (joint W n d) :=
  fun j hj i n lo hi d => Cohorts.Offset.fourCheck_of_guide1 _ (jointValid1 W ready j hj i n lo hi d)

#print axioms jointValid1
#print axioms plainChecks_localFour_shared
#print axioms fourCheck_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
