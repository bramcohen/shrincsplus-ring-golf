import Alias29EndRoot
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoOut8x1x0 : Memo := (.fork 1088 (.fork 1056 (.put 1 0 0 (0x16e2f30cf427edfc00))
(.put 1 1 0 (0x2c322bfd373fb640785afdb70280)))
(.fork 1120 (.put 1 2 0 (0xf90f303abe4e5ad050f80d71bef6b2267b820))
(.fork 1152 (.put 1 3 0 (0x2b03d50a8976ce19a5d802caa2a8f004c89b37378d24a38))
(.put 1 4 0 (0x45da71dd8ea80e54fddc0ab6d4076a140fc9bd67dea9eb391e37d728)))))
theorem passOut8x1x0 : memoOut8x1x0.test (stageF book8 previous)=true := by decide +kernel
end Alias29.FastEnd

end
