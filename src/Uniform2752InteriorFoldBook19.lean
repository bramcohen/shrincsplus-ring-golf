import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q19
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0x6c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006d006d006d006d006d006d006c006c006b006b006c006d006e00710077007c007c0076006b005c004b00380013
def d : ℕ := 0x6c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006d006d006d006d006d006d006c006c006b006b006c006d006e00710077007c007c0076006b005c004b0000
noncomputable def xs := stream 19 cap28 u d (eval% unpackHeights 0x11d8aa818ec5540c762aa063b155031d8aa818ec5540c762aa063b155031d8aa818ec5540c762aa063b155031d8aa818ec5540c762aa063b155031d8aa818ec5540c762aa063b155031d8aa818ec5540c762aa064b1550319fb2a063b095031d84a818ec2540c7612a0702d55032582a81c0a281b82a206e2a8805fdca44031ebbaa019f28fbba806bd23e41fa00dfac7de40e7a47e80ef947e43dee87fd7)
theorem valid' : valid 19 cap28 := by decide +kernel
theorem good' : good 19 cap28 u d xs = true := by decide +kernel
theorem book : Book 19 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q19
