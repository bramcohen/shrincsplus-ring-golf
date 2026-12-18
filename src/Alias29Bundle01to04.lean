import Alias29SafetyBundle
import Alias29Check01H
import Alias29Check01I
import Alias29Check02H
import Alias29Check02I
import Alias29Check03H
import Alias29Check03I
import Alias29Check04H
import Alias29Check04I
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
theorem safe04 : SizeBundle 4 := by
  constructor
  · exact smallAt (q:=4) (u:=16) (d:=1) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size1u16
  · exact smallAt (q:=4) (u:=16) (d:=2) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size2u16
  · exact smallAt (q:=4) (u:=16) (d:=3) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size3u16
  · exact smallAt (q:=4) (u:=16) (d:=4) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size4u16
  · exact smallAt (q:=4) (u:=16) (d:=5) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size5u16
  · exact smallAt (q:=4) (u:=16) (d:=6) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size6u16
  · exact smallAt (q:=4) (u:=16) (d:=7) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size7u16
  · exact smallAt (q:=4) (u:=16) (d:=8) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size8u16
  · exact smallAt (q:=4) (u:=16) (d:=9) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size9u16
  · exact smallAt (q:=4) (u:=16) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size10u16
  · exact smallAt (q:=4) (u:=32) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size10u32
  · exact smallAt (q:=4) (u:=64) (d:=10) (by decide) (by unfold Width;decide) (by decide) Integer.Alias29Check04.size10u64
#print axioms safe04
theorem cover01to04 (i : Fin 28) (h : 1 ≤ i.val+1 ∧ i.val+1 ≤ 4) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  rcases i with ⟨i,e⟩
  simp only at h
  have hl : 0 ≤ i := by omega
  have hh : i ≤ 3 := by omega
  interval_cases i
  · exact ⟨safe01,load01⟩
  · exact ⟨safe02,load02⟩
  · exact ⟨safe03,load03⟩
  · exact ⟨safe04,load04⟩
#print axioms cover01to04
end Short2755.Primary.RootGame.Alias29.Reentry
