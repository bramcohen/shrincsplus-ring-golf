import Alias29SafetyBundle
import Alias29Check03H
import Alias29Check03I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe03 : SizeBundle 3 := by
  constructor
  · exact smallAt (q:=3) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size1u16
  · exact smallAt (q:=3) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size2u16
  · exact smallAt (q:=3) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size3u16
  · exact smallAt (q:=3) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size4u16
  · exact smallAt (q:=3) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size5u16
  · exact smallAt (q:=3) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size6u16
  · exact smallAt (q:=3) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size7u16
  · exact smallAt (q:=3) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size8u16
  · exact smallAt (q:=3) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size9u16
  · exact smallAt (q:=3) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size10u16
  · exact smallAt (q:=3) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size10u32
  · exact smallAt (q:=3) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check03.size10u64
#print axioms safe03
theorem row3 : SizeBundle 3 ∧ ∀ k, LiteralProof k ⟨2, by omega⟩ := ⟨safe03,load03⟩
#print axioms row3
end Short2755.Primary.RootGame.Alias29.Reentry
