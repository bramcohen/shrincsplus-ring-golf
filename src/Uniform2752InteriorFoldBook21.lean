import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q21
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x7e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007d007d007c007b007b007c007b007c007f008400880086007e00710060004d00380015
def d : ℕ := 0x7e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007d007d007c007b007b007c007b007c007f008400880086007e00710060004d0000
noncomputable def xs := stream 21 cap28 u d (eval% unpackHeights 0x25b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a065b095032d84a8196c2540cb612a064b095033582a8196c1540cb62a80651f05500ca3e12a005fc75d400c7907e790033e81f9e0035ea1f28fc806fd63e41f9039e81f780ef947e43dee87fd7)
theorem valid' : valid 21 cap28 := by decide +kernel
theorem good' : good 21 cap28 u d xs = true := by decide +kernel
theorem book : Book 21 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q21
