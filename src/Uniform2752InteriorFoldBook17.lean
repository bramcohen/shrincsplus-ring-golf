import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q17
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x5e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005d005d005d005e005e005f0063006a00700072006e00650058004900380011
def d : ℕ := 0x5e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005e005d005d005d005e005e005f0063006a00700072006e0065005800490000
noncomputable def xs := stream 17 cap28 u d (eval% unpackHeights 0x86c5540c362aa061b155030d8aa8186c5540c362aa061b155030d8aa8186c5540c362aa061b155030d8aa8186c5540c362aa061b155030d8aa8186c5540c362aa061b155030d8aa8186c5540c362aa061b155030d8aa8186c5540c362aa061b1550311faaa0623f5540c560aa061b1450381410315aa081c0c2005fc5710031ecea0067ca3ef406c35e91f20fc806fd23e41f9039e81f780ef947e43dee87fd7)
theorem valid' : valid 17 cap28 := by decide +kernel
theorem good' : good 17 cap28 u d xs = true := by decide +kernel
theorem book : Book 17 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q17
