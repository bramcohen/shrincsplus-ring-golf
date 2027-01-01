import Uniform2752CertificateLow
import Uniform2752CertificatePrice
import SignLogCapMomentFresh2752
import Uniform2752CertificateJoint
import Uniform2752CertificateWalk

/-! Full-table certificate from the remaining supplier inputs. See CertificateInputs2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Paths Batch Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
set_option autoImplicit false

def CertificateSources : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
      ∀ c ∈ cases selected k q,
        Nonempty (SourceCheck (physicalSource k q lo hi place menu) c fastJointKernel)

def CertificatePairs : Prop := PairBound fastJointKernel cs75
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

namespace Uniform2752Certificate2752
open ShrincsGolf Alias29.U2752 Alias29.U2752.LogCap.Price
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

theorem certificate_reduced (p : Sheet)
    (segments : ∀ sk, Message → CertificateSegments (certificate_domain sk → BitVec 256))
    -- CERT.3.2.2 and CERT.3.2.8
    (setup : ∀ sk, SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (fun m => sheet_trace p (segments sk m).trace)))
    -- CERT.3.2.4
    (skip : ∀ sk m i, i < 2^25 → ∀ j,
      part p (sheet_trace p (segments sk m).trace) i j .skip ≤ weight (sheet_trace p (segments sk m).trace) i j * p.skip j)
    -- CERT.3.2.6
    (fresh : ∀ sk m i, i < 2^25 → ∀ j,
      let t := sheet_trace p (segments sk m).trace
      part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j)
    -- CERT.3.2.7
    (replay : ∀ sk m, Replay p (sheet_trace p (segments sk m).trace))
    -- R.1–14 via reader_of_certificate_leaves
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    -- L.3.2
    (data : CertificateSources)
    -- L.3.4.1
    (pairBound_all_75 : CertificatePairs)
    -- CERT.8.2.4.6
    (offer : LogCap.OwnerWalk.OfferEdge) :
    ShrincsGolf.Certificate images2752 502029 :=
  certificate_of_final_rows (price_of_sheet p (fun sk m => (segments sk m).trace) setup
    (fun sk m i _ => (segments sk m).frozen p i) skip fresh replay) reader
    (certificate_joint data pairBound_all_75) (LogCap.OwnerWalk.walk_with_initial offer)

/-- The reduced certificate on the checked sheet and the installed keyed execution. -/
theorem certificate_reduced_concrete
    (setup : ∀ sk, SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (fun m => sheet_trace sheet15Flow (certificateSegments2752 sk m).trace)))
    (skip : ∀ sk m i, i < 2^25 → ∀ j,
      let t := sheet_trace sheet15Flow (certificateSegments2752 sk m).trace
      part sheet15Flow t i j .skip ≤ weight t i j * sheet15Flow.skip j)
    (fresh : ∀ sk m i, i < 2^25 → ∀ j,
      let t := sheet_trace sheet15Flow (certificateSegments2752 sk m).trace
      part sheet15Flow t i j .fresh ≤ sheet15Flow.gain 2 * t.inner i j 2 +
        weight t i j * sheet15Flow.loss 2 j)
    (replay : ∀ sk m, Replay sheet15Flow (sheet_trace sheet15Flow (certificateSegments2752 sk m).trace))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (data : CertificateSources)
    (pairBound_all_75 : CertificatePairs)
    (offer : LogCap.OwnerWalk.OfferEdge) :
    ShrincsGolf.Certificate images2752 502029 :=
  certificate_reduced sheet15Flow certificateSegments2752 setup skip fresh replay
    reader data pairBound_all_75 offer

#print axioms certificate_reduced_concrete
#print axioms certificate_reduced
end Uniform2752Certificate2752
