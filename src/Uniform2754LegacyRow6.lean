import Alias29SafetyBundle
import Alias29Check06H
import Alias29Check06I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe06 : SizeBundle 6 := by
  constructor
  · exact smallAt (q:=6) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size1u16
  · exact smallAt (q:=6) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size2u16
  · exact smallAt (q:=6) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size3u16
  · exact smallAt (q:=6) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size4u16
  · exact smallAt (q:=6) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size5u16
  · exact smallAt (q:=6) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size6u16
  · exact smallAt (q:=6) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size7u16
  · exact smallAt (q:=6) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size8u16
  · exact smallAt (q:=6) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size9u16
  · exact smallAt (q:=6) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size10u16
  · exact smallAt (q:=6) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size10u32
  · exact smallAt (q:=6) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check06.size10u64
#print axioms safe06
theorem row6 : SizeBundle 6 ∧ ∀ k, LiteralProof k ⟨5, by omega⟩ := ⟨safe06,load06⟩
#print axioms row6
end Short2755.Primary.RootGame.Alias29.Reentry
