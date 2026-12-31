import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q25
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009b009c009b009b009d009f009f009a008e007d0068005100380019
def d : ℕ := 0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009b009c009b009b009d009f009f009a008e007d006800510000
noncomputable def xs := stream 25 cap28 u d (eval% unpackHeights 0xa2c2940d1614a068b0a5034585281a2c2940d1614a068b0a5034585281a2c2940d1614a068b0a5034585281a2c2940d1614a068b0a5034585281a2c2940d1614a068b0a5034585281a2c2940d1614a068b0a5034585281a2c2940d1614a068b0a50345852819ec2940d07eb2819c7c0950330fa12a0651f46540c83f4ca805fc720fd28063dca3f3a8067cc3e61f7900d7a47ca3eea06fd43e51f9039e91f750ef947e43dee87fd7)
theorem valid' : valid 25 cap28 := by decide +kernel
theorem good' : good 25 cap28 u d xs = true := by decide +kernel
theorem book : Book 25 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q25
