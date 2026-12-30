import Uniform2754ChainRimBridge
import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointBase22
namespace RadiusMini.Trial
namespace Probe
def feeRows : List (List Nat) := eval% (List.range 6).map (fun c =>
  (List.range (23-c)).map
    (Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.nums c))

def fee (c j : Nat) := ((feeRows[c]?).getD [])[j]?.getD 0
end Probe
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
theorem sameFees : ∀ c : Fin 6, ∀ j : Fin 23, Probe.fee c.val j.val = fee c.val j.val := by
  decide +kernel
#print axioms sameFees
end RadiusMini.Trial
