import Uniform2754FinalPacketTransfer21
import RateBridge
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
set_option autoImplicit false

/- The `Installation` structure and its mean bound, in a module that does not import the legacy chain. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open ShrincsGolf (Message)

namespace JointServices
namespace KeptNet
open scoped BigOperators
open _root_.Alias29.U2754.Images (Packet RawTable layouts unpackCoefficients fieldCount installedTransfer install request)
set_option synthInstance.maxSize 35000

structure Installation where
  seed : BitVec 128
  domain : Finset Query
  cover : ∀ i, request seed i ∈ domain
  reward : (↥domain → BitVec 256) → ℝ
  run : RawTable → ℚ
  pay : (Packet → List ℕ) → ℚ
  nn : ∀ u ∈ layouts, 0 ≤ pay u
  perRaw : ∀ r, (𝔼 z, reward (install seed domain cover r z)) ≤ (run r:ℝ)
  cost : ∀ u ∈ layouts, (∑ r : RawTable with unpackCoefficients r = u, run r) ≤
      ((univ.filter fun r : RawTable => unpackCoefficients r = u).card : ℚ) * pay u

def Installation.value (i : Installation) := ENNReal.ofReal (𝔼 h, i.reward h)
def Installation.ideal (i : Installation) :=
  ENNReal.ofReal ((∑ u ∈ layouts, i.pay u : ℚ) / (fieldCount:ℝ))

theorem installationMean {B : Type} (prior : ProbComp B) (i : B → Installation) :
    expectedValue prior (fun b => (i b).value) ≤
      ENNReal.ofReal (biasFactor:ℝ) * expectedValue prior (fun b => (i b).ideal) := by
  rw [mul_comm, ← expectedValue_mul_const]
  apply expectedValue_mono_of_support
  intro b _
  rw [mul_comm]
  let j := i b
  exact installedTransfer j.seed j.domain j.cover j.reward j.run j.pay j.nn j.perRaw j.cost j.ideal le_rfl


end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
