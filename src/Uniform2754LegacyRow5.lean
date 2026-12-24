import Alias29SafetyBundle
import Alias29Check05H
import Alias29Check05I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe05 : SizeBundle 5 := by
  constructor
  · exact smallAt (q:=5) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size1u16
  · exact smallAt (q:=5) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size2u16
  · exact smallAt (q:=5) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size3u16
  · exact smallAt (q:=5) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size4u16
  · exact smallAt (q:=5) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size5u16
  · exact smallAt (q:=5) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size6u16
  · exact smallAt (q:=5) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size7u16
  · exact smallAt (q:=5) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size8u16
  · exact smallAt (q:=5) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size9u16
  · exact smallAt (q:=5) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size10u16
  · exact smallAt (q:=5) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size10u32
  · exact smallAt (q:=5) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check05.size10u64
#print axioms safe05
theorem row5 : SizeBundle 5 ∧ ∀ k, LiteralProof k ⟨4, by omega⟩ := ⟨safe05,load05⟩
#print axioms row5
end Short2755.Primary.RootGame.Alias29.Reentry
