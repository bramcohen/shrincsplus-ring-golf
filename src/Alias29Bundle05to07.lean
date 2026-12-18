import Alias29SafetyBundle
import Alias29Check05H
import Alias29Check05I
import Alias29Check06H
import Alias29Check06I
import Alias29Check07H
import Alias29Check07I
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
theorem safe07 : SizeBundle 7 := by
  constructor
  · exact Integer.Alias29Check07.size1u16
  · exact Integer.Alias29Check07.size2u16
  · exact Integer.Alias29Check07.size3u16
  · exact Integer.Alias29Check07.size4u16
  · exact Integer.Alias29Check07.size5u16
  · exact Integer.Alias29Check07.size6u16
  · exact Integer.Alias29Check07.size7u16
  · exact Integer.Alias29Check07.size8u16
  · exact Integer.Alias29Check07.size9u16
  · exact Integer.Alias29Check07.size10u16
  · exact Integer.Alias29Check07.size10u32
  · exact Integer.Alias29Check07.size10u64
#print axioms safe07
theorem cover05to07 (i : Fin 28) (h : 5 ≤ i.val+1 ∧ i.val+1 ≤ 7) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 4 ≤ i := by omega
  have hh : i ≤ 6 := by omega
  interval_cases i
  · exact ⟨safe05,load05⟩
  · exact ⟨safe06,load06⟩
  · exact ⟨safe07,load07⟩
#print axioms cover05to07
end Short2755.Primary.RootGame.Alias29.Reentry
