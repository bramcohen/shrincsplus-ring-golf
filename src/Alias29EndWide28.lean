import Alias29EndTails
import Alias29EndBundle48
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
def row28 : Book := bankEnd144
theorem rowOk28 : row28.valid := okEnd144
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack28z0 : Memo := (.put 0 28 0 (0x8148a41553a44fa751e9f06cf5299ee0b815c6f59e80f95c4c1a9256c78a5f9fab386db931b912ae6b98f9f0780c892be7ce8843419f350bfec89f08))
theorem passBack28z0 : memoBack28z0.test (stageB row28 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack28z1 : Memo := (.put 1 28 0 (-0x8148a41553a44fa751e9f06cf5299ee0b815c6f59e80f95c4c1a9256c78a5f9fab386db931b912ae6b98f9f0780c892be7ce8843419f350bfec89f08))
theorem passBack28z1 : memoBack28z1.test (stageB row28 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack28z2 : Memo := (.put 2 28 0 (0x8148a41553a44fa751e9f06cf5299ee0b815c6f59e80f95c4c1a9256c78a5f9fab386db931b912ae6b98f9f0780c892be7ce8843419f350bfec89f08))
theorem passBack28z2 : memoBack28z2.test (stageB row28 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack28z3 : Memo := (.put 3 28 0 (-0x8148a41553a44fa751e9f06cf5299ee0b815c6f59e80f95c4c1a9256c78a5f9fab386db931b912ae6b98f9f0780c892be7ce8843419f350bfec89f08))
theorem passBack28z3 : memoBack28z3.test (stageB row28 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoBack28z4 : Memo := (.put 4 28 0 (0x8148a41553a44fa751e9f06cf5299ee0b815c6f59e80f95c4c1a9256c78a5f9fab386db931b912ae6b98f9f0780c892be7ce8843419f350bfec89f08))
theorem passBack28z4 : memoBack28z4.test (stageB row28 tailFn)=true := by decide +kernel
end Alias29.FastEnd

end
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 700000000
theorem universal28x0 (L : Book) (ok : L.valid) :
    memoBack28z0.test (stageB L tailFn)=true := by
  rw [backSwap L row28 ok rowOk28]
  exact passBack28z0
theorem universal28x1 (L : Book) (ok : L.valid) :
    memoBack28z1.test (stageB L tailFn)=true := by
  rw [backSwap L row28 ok rowOk28]
  exact passBack28z1
theorem universal28x2 (L : Book) (ok : L.valid) :
    memoBack28z2.test (stageB L tailFn)=true := by
  rw [backSwap L row28 ok rowOk28]
  exact passBack28z2
theorem universal28x3 (L : Book) (ok : L.valid) :
    memoBack28z3.test (stageB L tailFn)=true := by
  rw [backSwap L row28 ok rowOk28]
  exact passBack28z3
theorem universal28x4 (L : Book) (ok : L.valid) :
    memoBack28z4.test (stageB L tailFn)=true := by
  rw [backSwap L row28 ok rowOk28]
  exact passBack28z4

end Alias29.FastEnd

end
