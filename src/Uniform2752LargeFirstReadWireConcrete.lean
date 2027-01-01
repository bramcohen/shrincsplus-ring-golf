import Uniform2752LargeFirstReadWireFunding
import Uniform2752LargeFirstReadLatePhysical

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small.FirstBooks Retained
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board

open Uniform2752InteriorBandTariffCheck (TK)

def frontCheck (e j : ℕ) (b : Bool) : Prop :=
  ∀ i : Fin 7, (upperRef 29 (Recorded.firstRate e j b) (5-j) b Q29.K).getD i.val 0 ≤
    (Recorded.price e j b).front i

theorem front_price (e j : ℕ) (b : Bool) (front : frontCheck e j b) (i : Fin 7) :
    ((upperRef 29 (Recorded.firstRate e j b) (5-j) b Q29.K).getD i.val 0 : ℚ) / SCALE ≤
      ((Recorded.price e j b).front i : ℚ) / 2^224 := by
  have den : (SCALE : ℚ) = 2^224 := by norm_num [SCALE]
  rw [den]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (front i)) (by norm_num)

theorem concrete_funding (e j : ℕ) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29))
    (hj : j < 36) (hb : FirstCover.supported 1 j b)
    (front : frontCheck e j b) (transport : TransportSpec e j b)
    (mid : ∀ s, j < s → s < 36 → Recorded.Selection e j b s) :
    Funding (Recorded.price e j b) TK menuTerms e j b (Recorded.firstRate e j b) := by
  have side := Recorded.side_valid e j b he hj hb
  refine ⟨hj,rfl,rfl,transport,?_,front_price e j b front 0,
    fun i => front_price e j b front i.succ,fun w s => physical_menu w e j b side mid hj s⟩
  change ((Recorded.price e j b).price j : ℚ) / 2^88 = 1
  rw [(Recorded.side_spec side).1]
  norm_num

#print axioms front_price
#print axioms concrete_funding
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
