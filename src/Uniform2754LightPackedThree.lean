import Uniform2754LightPackedComplete
import Uniform2754ChainThreeBook

/-! UNTESTED. NEEDS THE w2-three OVERLAY (module `Uniform2754ChainThreeBook` is not on main or on this branch,
and it also needs the w4-kh overlay for its own imports).
The final assembly with the `three` field taken from W2's `Project.byBooks`: the books `C` and the per-load
excess budget `bound` (as stated in `byBooks`, over `recordedExcess`, `reserveTicks` and `debit`) are the
explicit hypotheses, next to `later`, `incomplete`, `late`, `plan`, `deep` of `packed_route_batchedFit_from_five`.
The theorem sits in the namespace and opens of `ThreeBook` so that the statement of `bound` resolves exactly
as in `byBooks`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project
open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept

theorem packed_route_batchedFit_from_books (C : Books)
    (bound : ∀ i, (∑ j, ∑ k, recordedExcess C i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k)
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, CompleteInvoice.Paid i ticks)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  packed_route_batchedFit_from_five (byBooks C bound) later incomplete late plan deep

#print axioms packed_route_batchedFit_from_books
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
