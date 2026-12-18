import Alias29EndRoot
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoOut8x0x0 : Memo := (.fork 64 (.fork 32 (.put 0 0 0 (0x0))
(.put 0 1 0 (0x0)))
(.fork 96 (.put 0 2 0 (0x1e2bb83e2da1091e7c62aa40000))
(.fork 128 (.put 0 3 0 (0x4b6f5895acee921b9e81e7a20c734e0194000))
(.put 0 4 0 (0x1cbff39c3ea0d6ee9fad320ab7bdbb8661d1ea4bd76c000)))))
theorem passOut8x0x0 : memoOut8x0x0.test (stageF book8 previous)=true := by decide +kernel
end Alias29.FastEnd

end
