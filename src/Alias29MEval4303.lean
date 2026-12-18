import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4303 : markValue 2 0 3 2 1 0 base = (0x0:Int) ∧
  markValue 2 0 3 2 1 1 base = (0x3ccc1a05f889161e00:Int) ∧
  markValue 2 0 3 2 1 2 base = (0x2ae581dc767bb93aeac00000000000000182dde66937e5d9c044e000:Int) ∧
  markValue 2 0 3 2 1 3 base = (0x16b3231021d2c8ace5694a0000000000019970b90afb98d324ece4d2000000000004ec5415f75c4cbc7e456f420000:Int) ∧
  markValue 2 0 3 2 2 0 base = (0x0:Int) ∧
  markValue 2 0 3 2 2 1 base = (0xd4080db617421725c7d800:Int) ∧
  markValue 2 0 3 2 2 2 base = (0x959a2eac9a2901950820c7000000000004aea262387d8b766aafe98a8000:Int) ∧
  markValue 2 0 3 2 3 0 base = (0x0:Int) := by decide +kernel
#print axioms meval4303
end Alias29.FastRows
