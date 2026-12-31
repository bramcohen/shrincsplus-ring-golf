import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q15
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x4e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004f005000510055005c006400680066005f005400470038000f
def d : ℕ := 0x4e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004f005000510055005c006400680066005f005400470000
noncomputable def xs := stream 15 cap28 u d (eval% unpackHeights 0x427ea88184fd510309faa20613f5440c27ea88184fd510309faa20613f5440c27ea88184fd510309faa20613f5440c27ea88184fd510309faa20613f5440c27ea88184fd510309faa20613f5440c27ea88184fd510309faa20613f5440c27ea88186c1440c360a2061b0510311f8a2062b0110315822018ac4100d04400d144002fe3280063ca841619f20fbca0b0d7a07c83ea1b0dfa87c83f0073d03e41f40ef947e43dee87fd7)
theorem valid' : valid 15 cap28 := by decide +kernel
theorem good' : good 15 cap28 u d xs = true := by decide +kernel
theorem book : Book 15 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q15
