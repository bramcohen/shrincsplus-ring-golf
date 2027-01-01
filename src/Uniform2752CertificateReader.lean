import ReaderInstalledSuffixBill2752

/-! Reader adapters for CertificateInputs2752. Let the spec determine the
paid-call family so that no second choice of base or input is made here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

variable {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {lo : 380724 ≤ Q} {hi : Q - 2 ≤ 2^127}

/-- R.13.4.3 supplies the issued field for the very same back table as R.13.5. -/
theorem certificate_issued {sel proj S} (spec : ConcreteDirectSpec a Q lo hi sel proj S) :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) := by
  letI := S.memberTab
  exact issuedEvidence_of_direct S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
    (messages a Q) spec.h_catalog spec.h_act_sub spec.h_excl spec.h_prod

#print axioms certificate_issued
/-- R.13.ASM for every panel in the installed projection. -/
def certificate_bounds {sel proj S} (spec : ConcreteDirectSpec a Q lo hi sel proj S) :=
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  fun b₀ => (boundsOpenOfInputs (remainingReaderHypotheses_of_spec spec) b₀).bounds

#print axioms certificate_bounds

open Short2755.Windows (castQ biasFactor)

/-- R.14.ASM for exactly the score used in certificate_bounds. -/
theorem certificate_transfer {sel proj S} (_spec : ConcreteDirectSpec a Q lo hi sel proj S) :
    letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) := by
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  exact S.transfer

#print axioms certificate_transfer

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
