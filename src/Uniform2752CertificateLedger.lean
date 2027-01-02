import Uniform2752InteriorLiveLedger
import Uniform2752CertificateLive

/-! LiveLedgerTotal2752. -/
namespace Uniform2752Certificate2752
open ShrincsGolf Alias29.U2752 Alias29.U2752.LogCap.Price
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open OracleComp Alias29.Contest Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem images2752_certificate_of_ledger
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (tests : LedgerTests jointLedgers) (pairs : CertificatePairs)
    (offer : LogCap.OwnerWalk.OfferEdge) :
    ShrincsGolf.Certificate images2752 502029 := by
  have done : images2752.Termination :=
    LogCap.Reserve.termination_of_walk KeygenTie.keyEvidence
      (LogCap.OwnerWalk.walk_with_initial offer)
  exact certificate_of_final_rows
    (fun sk => FreshCut.sign_price_of_live_estimates sk done (sign_subset_certificate sk)
      (fun _ h => Finset.mem_union.mpr (.inl h)) (x sk))
    reader (certificate_joint_of_ledger tests pairs) (LogCap.OwnerWalk.walk_with_initial offer)

#print axioms images2752_certificate_of_ledger
end Uniform2752Certificate2752
