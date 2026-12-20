import Uniform2754CarrierFifthMargin
import Uniform2754CarrierDay16Tier33
import Uniform2754CarrierDay16Tier35
import Uniform2754CarrierDay16Tier38
import Uniform2754CarrierDay16Tier41
import Uniform2754CarrierDay16Tier44
import Uniform2754CarrierDay16Tier46
import Uniform2754CarrierDay16Tier50
import Uniform2754CarrierDay16Tier54

/-! The eight last projections tolerate a common 33/32 multiplier. -/
open Uniform2754.CarrierPacked
noncomputable section
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Tier33
theorem margin (q : Nat) (hq : q < 35) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier33

namespace Tier35
theorem margin (q : Nat) (hq : q < 37) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier35

namespace Tier38
theorem margin (q : Nat) (hq : q < 40) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier38

namespace Tier41
theorem margin (q : Nat) (hq : q < 43) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier41

namespace Tier44
theorem margin (q : Nat) (hq : q < 46) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier44

namespace Tier46
theorem margin (q : Nat) (hq : q < 48) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier46

namespace Tier50
theorem margin (q : Nat) (hq : q < 52) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier50

namespace Tier54
theorem margin (q : Nat) (hq : q < 56) :
    33 * (parts.map (fun p => p.cost q)).sum ≤ 32 * (nums[q]?.getD 0 * 2^277) := by
  apply acceptedMargin (b := 1024) _ q hq
  decide +kernel
#print axioms margin
end Tier54
end
