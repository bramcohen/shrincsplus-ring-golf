import Alias29SafetyBundle
import Alias29Check01H
import Alias29Check01I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe01 : SizeBundle 1 := by
  constructor
  · exact smallAt (q:=1) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size1u16
  · exact smallAt (q:=1) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size2u16
  · exact smallAt (q:=1) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size3u16
  · exact smallAt (q:=1) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size4u16
  · exact smallAt (q:=1) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size5u16
  · exact smallAt (q:=1) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size6u16
  · exact smallAt (q:=1) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size7u16
  · exact smallAt (q:=1) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size8u16
  · exact smallAt (q:=1) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size9u16
  · exact smallAt (q:=1) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size10u16
  · exact smallAt (q:=1) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size10u32
  · exact smallAt (q:=1) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check01.size10u64
#print axioms safe01
theorem row1 : SizeBundle 1 ∧ ∀ k, LiteralProof k ⟨0, by omega⟩ := ⟨safe01,load01⟩
#print axioms row1
end Short2755.Primary.RootGame.Alias29.Reentry
