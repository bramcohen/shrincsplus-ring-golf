import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q23
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x8f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008e008d008c008b008b008c008b008c008e009100930090008600770064004f00380017
def d : ℕ := 0x8f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008f008e008d008c008b008b008c008b008c008e009100930090008600770064004f0000
noncomputable def xs := stream 23 cap28 u d (eval% unpackHeights 0x9ac5940cd62ca066b16503358b2819ac5940cd62ca066b16503358b2819ac5940cd62ca066b16503358b2819ac5940cd62ca066b16503358b2819ac5940cd62ca066b16503358b2819ac5940cd62ca066b16503358b2819ac2940cd614a066b16503358528198fd650335832819ac5540cd62aa0661f05900c83eb32005fc7aa0031ee41f7a0033e51f28f907d4035e91f28fd006fd63e41f9039e91f780ef947e43dee87fd7)
theorem valid' : valid 23 cap28 := by decide +kernel
theorem good' : good 23 cap28 u d xs = true := by decide +kernel
theorem book : Book 23 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q23
