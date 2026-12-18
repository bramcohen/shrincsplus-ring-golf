import Uniform2754CallsFixedSigner
namespace Uniform2754.Calls.Fixed
open Hypertree (State TopTable Policy topCalls Path)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000
variable {H : Type} {addr : Layout}

def maskedPolicy (d : Policy H addr) (defaults : Path) : Policy H addr :=
  fun o n j h => maskedNext (d o n j h) defaults

theorem maskedSigner (d : Policy H addr) (defaults : Path) (n : ℕ) (initial : TopTable → State H) :
    (𝔼 o, R ^ topCalls o * R *
      (𝔼 w,fixedRun (maskedPolicy d defaults o) n 0 (initial o) w)) < (2:ℝ)^16 :=
  fixedSigner (maskedPolicy d defaults)
    (fun o m j h a k => masked_local (d o m j h) a k defaults) n initial

#print axioms maskedSigner
end
end Uniform2754.Calls.Fixed
