import Uniform2754WarmReplayJoined
import Uniform2754WarmReplayJoin900
import Uniform2754WarmReplayEarly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
set_option maxRecDepth 24000

theorem confirmed (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  earlyReplay midpoint_verified S900.allDigits c h hc hh

#print axioms confirmed
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
