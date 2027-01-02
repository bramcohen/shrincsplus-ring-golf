import Uniform2752CertificateOwnerWalk
import Uniform2752CertificateLive

/-! OwnerWalkBundle2752. -/
namespace Uniform2752Certificate2752
open ShrincsGolf Alias29.U2752 Alias29.U2752.LogCap.Price
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open OracleComp Alias29.Contest Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem images2752_certificate_with_walk
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (data : CertificateSources) (pairs : CertificatePairs) :
    ShrincsGolf.Certificate images2752 502029 :=
  images2752_certificate_of_live x reader data pairs LogCap.OwnerWalk.installed_offer_edge

/-- Certificate assembly with both `OfferEdge` and `L.3.4.1` (`CertificatePairs`) discharged. -/
theorem images2752_certificate_with_walk_and_pairs
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (data : CertificateSources) :
    ShrincsGolf.Certificate images2752 502029 :=
  images2752_certificate_with_walk x reader data certificate_pairs

/-- Certificate assembly via the `L.3.ASM` live-case route (`LiveChecks`), discharging both
    `OfferEdge` and `L.3.4.1` without requiring cross-case common-menu agreement or
    certificates on zero-mass selected cases. -/
theorem images2752_certificate_with_walk_of_live
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (checks : LiveChecks (Bands.Dated.kernel (supplyOf jointLedgers))) :
    ShrincsGolf.Certificate images2752 502029 := by
  have done : images2752.Termination := LogCap.OwnerWalk.installed_walk_termination
  have laws := fun sk => certificate_live_stages sk done (x sk)
  exact certificate_of_final_rows
    (price_of_sheet sheet15Flow (fun sk m => (installedSegments sk m).trace) setup_certificate_live
      (fun sk m i _ => (installedSegments sk m).frozen sheet15Flow i)
      (fun sk m => (laws sk m).1.skip)
      (fun sk m => (laws sk m).1.ht2)
      (fun sk m => (laws sk m).2))
    reader (interior_joint_bound_of_live checks) LogCap.OwnerWalk.installed_owner_walk

/-- Certificate assembly via canonical `jointLedgers` (`LedgerTests jointLedgers`). -/
theorem images2752_certificate_with_walk_of_ledgers
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (tests : LedgerTests jointLedgers) :
    ShrincsGolf.Certificate images2752 502029 :=
  images2752_certificate_with_walk_of_live x reader (liveOfFixed (fixedOfLedgers tests))

#print axioms images2752_certificate_with_walk
#print axioms images2752_certificate_with_walk_and_pairs
#print axioms images2752_certificate_with_walk_of_live
#print axioms images2752_certificate_with_walk_of_ledgers
end Uniform2752Certificate2752
