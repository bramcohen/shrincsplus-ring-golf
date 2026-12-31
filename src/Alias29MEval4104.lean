import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4104 : markValue 2 0 1 2 3 1 base = (0x30bb19479a1d8dce514e00000000000006efa5e1418cc78a6fba38000000000000358c543a41b31de99eec28000000000000715ad4e34459d78b41f4440000:Int) ∧
  markValue 2 0 1 2 4 0 base = (0xd62065f95c81c0dac4c00000000000002fda249318248c8e935300000000000002efd20a47efda7c8e87618000000000000556c5750f63453729aea200000:Int) ∧
  markValue 2 0 1 3 0 1 base = (0x0:Int) ∧
  markValue 2 0 1 3 0 2 base = (0x0:Int) ∧
  markValue 2 0 1 3 0 3 base = (0x0:Int) ∧
  markValue 2 0 1 3 1 0 base = (0x0:Int) ∧
  markValue 2 0 1 3 1 1 base = (0x0:Int) ∧
  markValue 2 0 1 3 1 2 base = (0xc62c306b98485fbf9b8000000000000007b345c9b7adfbf2aebd200000:Int) := by decide +kernel
#print axioms meval4104
end Alias29.FastRows

-- Paired timing sample of twenty modules.
