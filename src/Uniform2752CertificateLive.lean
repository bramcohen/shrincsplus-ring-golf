import Uniform2752CertificateSegments
import Uniform2752CertificateReduced

/-! CertificateLiveAssembly2752. -/
namespace Uniform2752Certificate2752
open ShrincsGolf Alias29.U2752 Alias29.U2752.LogCap.Price
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open OracleComp Alias29.Contest Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem sign_subset_certificate (sk : SecretKey) (m : Message) :
    footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆
      certificate_domain sk := by
  intro q h
  exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩))

theorem setup_certificate_live (sk : SecretKey) :
    SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (fun m => sheet_trace sheet15Flow (installedSegments sk m).trace)) := by
  rw [show (fun m => sheet_trace sheet15Flow (installedSegments sk m).trace) =
    FreshCut.onTables (D := certificate_domain sk) sk (treeF sk) (markF sk)
      from funext (installedSegments_eq sk)]
  exact FreshCut.keyed_setup_tables sk

theorem certificate_live_stages (sk : SecretKey) (done : images2752.Termination)
    (x : FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (m : Message) :
    let t := sheet_trace sheet15Flow (installedSegments sk m).trace
    StageLaws sheet15Flow t ∧ Replay sheet15Flow t := by
  dsimp only
  rw [installedSegments_eq]
  exact ⟨FreshCut.table_laws sk (treeF sk) (markF sk) done (sign_subset_certificate sk)
      (FreshCut.table_inputs_of_live sk _ _ done (sign_subset_certificate sk) x) m,
    FreshCut.replay_on_tables sk _ _ done (sign_subset_certificate sk) x m⟩

theorem images2752_certificate_of_live
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (data : CertificateSources) (pairs : CertificatePairs)
    (offer : LogCap.OwnerWalk.OfferEdge) :
    ShrincsGolf.Certificate images2752 502029 := by
  have done : images2752.Termination :=
    LogCap.Reserve.termination_of_walk KeygenTie.keyEvidence
      (LogCap.OwnerWalk.walk_with_initial offer)
  have laws := fun sk => certificate_live_stages sk done (x sk)
  exact certificate_of_segments sheet15Flow installedSegments setup_certificate_live
    (fun sk m => (laws sk m).1.skip)
    (fun sk m => (laws sk m).1.ht2)
    (fun sk m => (laws sk m).2) reader data pairs offer

#print axioms sign_subset_certificate
#print axioms setup_certificate_live
#print axioms certificate_live_stages
#print axioms images2752_certificate_of_live
end Uniform2752Certificate2752
