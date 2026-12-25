import Alias29SafetyBundle
import Alias29Check02H
import Alias29Check02I
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
theorem safe02 : SizeBundle 2 := by
  constructor
  · exact smallAt (q:=2) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size1u16
  · exact smallAt (q:=2) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size2u16
  · exact smallAt (q:=2) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size3u16
  · exact smallAt (q:=2) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size4u16
  · exact smallAt (q:=2) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size5u16
  · exact smallAt (q:=2) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size6u16
  · exact smallAt (q:=2) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size7u16
  · exact smallAt (q:=2) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size8u16
  · exact smallAt (q:=2) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size9u16
  · exact smallAt (q:=2) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size10u16
  · exact smallAt (q:=2) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size10u32
  · exact smallAt (q:=2) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check02.size10u64
#print axioms safe02
theorem row2 : SizeBundle 2 ∧ ∀ k, LiteralProof k ⟨1, by omega⟩ := ⟨safe02,load02⟩
#print axioms row2
end Short2755.Primary.RootGame.Alias29.Reentry
