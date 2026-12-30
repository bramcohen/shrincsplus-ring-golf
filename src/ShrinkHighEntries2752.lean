import Uniform2754PairedHighCaps
import Uniform2754PairedHighQ30Entry
import Uniform2754PairedHighQ34Entry

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 24000

theorem starts30_16 : startsAt 0 30 = Q30Entry.starts16 := rfl
#print axioms starts30_16
theorem starts30_32 : startsAt 1 30 = Q30Entry.starts32 := rfl
#print axioms starts30_32
theorem starts34_16 : startsAt 0 34 = Q34Entry.starts16 := rfl
#print axioms starts34_16
theorem starts34_32 : startsAt 1 34 = Q34Entry.starts32 := rfl
#print axioms starts34_32
theorem starts34_64 : startsAt 2 34 = Q34Entry.starts64 := rfl
#print axioms starts34_64

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
