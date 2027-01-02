import Uniform2752CertificatePrice
import SignLogCapMomentReplayPrice2752

/-! CertificateLiveAssembly2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open SignerLog (sub)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

namespace CertificateSegments
variable {X Y : Type} (s : CertificateSegments X) (f : Y → X)

def restrictAlong : CertificateSegments Y where
  fee0 y := s.fee0 (f y)
  stepFee i y := s.stepFee i (f y)
  live0 y := s.live0 (f y)
  nextLive i y := s.nextLive i (f y)
  kind i y := s.kind i (f y)

theorem live_restrict :
    (s.restrictAlong f).trace.live = fun i y => s.trace.live i (f y) := by
  funext i y
  change segmentLive (fun z => s.live0 (f z)) (fun k z => s.nextLive k (f z)) i y =
    segmentLive s.live0 s.nextLive i (f y)
  induction i with
  | zero => rfl
  | succ i ih => simp only [segmentLive, ih]

theorem fee_restrict :
    (s.restrictAlong f).trace.fee = fun i y => s.trace.fee i (f y) := by
  change segmentFee (fun z => s.fee0 (f z)) (fun k z => s.stepFee k (f z))
      (s.restrictAlong f).trace.live =
    fun i y => segmentFee s.fee0 s.stepFee s.trace.live i (f y)
  rw [live_restrict]
  funext i y
  induction i with
  | zero => rfl
  | succ i ih => simp only [segmentFee, ih]

theorem sheet_restrict [Fintype Y] (p : Sheet) :
    sheet_trace p (s.restrictAlong f).trace =
      ⟨fun i y => s.trace.fee i (f y), fun i y => s.trace.live i (f y),
       fun i y => s.kind i (f y), sheetInner p (fun i y => s.trace.fee i (f y))
         (fun i y => s.trace.live i (f y))⟩ := by
  unfold sheet_trace
  rw [fee_restrict, live_restrict] <;> rfl

#print axioms live_restrict
#print axioms fee_restrict
#print axioms sheet_restrict
end CertificateSegments

def keyedSegments (sk : SecretKey) {D : Finset Query} : CertificateSegments (Sample D) :=
  let r := readyOf (D := D) sub sk (treeK sk) (markK sk)
  ⟨fee0 sub sk r, stepFee sub sk r, live0 sub sk r, nextLive sub sk r,
    kindAt sub sk (treeK sk) (markK sk)⟩

def installedSegments (sk : SecretKey) (m : Message) :
    CertificateSegments (certificate_domain sk → BitVec 256) :=
  (keyedSegments (D := certificate_domain sk) sk).restrictAlong (fun g => (m,g))

theorem installedSegments_eq (sk : SecretKey) (m : Message) :
    sheet_trace sheet15Flow (installedSegments sk m).trace =
      FreshCut.onTables (D := certificate_domain sk) sk (treeF sk) (markF sk) m :=
  CertificateSegments.sheet_restrict (keyedSegments (D := certificate_domain sk) sk)
    (fun g : certificate_domain sk → BitVec 256 => (m,g)) sheet15Flow

#print axioms installedSegments_eq
end
end Alias29.U2752.LogCap.Price
