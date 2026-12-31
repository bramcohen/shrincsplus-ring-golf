import Uniform2752FirstBookStream
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q27
open Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def u : ℕ := 0xb500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b400b400b400b400b400b400b400b400b300b200b100af00ae00ad00ad00ac00ab00ac00ad00ab00a400960083006c00530038001b
def d : ℕ := 0xb500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b500b400b400b400b400b400b400b400b400b300b200b100af00ae00ad00ad00ac00ab00ac00ad00ab00a400960083006c00530000
noncomputable def xs := stream 27 cap28 u d (eval% unpackHeights 0xa2d6610d16b30868b5984345acc21a2d6610d16b30868b5984345acc21a2d6610d16b30868b5984345acc21a2d6610d16b30868b5984345acc21a2d6610d16b30868b598433dacc21a6c5a10d362d0868b5684345ab421a2d5a10d16ad0868b568433dab421a2d1a10d03e034219c7c0684338f8aca0651f56940c83eaf4a017f483ef3a8063e20f907de4033e61f30fbba01af48f947c83ea06fd43e51f9039e91f750ef947e43dee87fd7)
theorem valid' : valid 27 cap28 := by decide +kernel
theorem good' : good 27 cap28 u d xs = true := by decide +kernel
theorem book : Book 27 cap28 u d := stream_book good'
#print axioms valid'
#print axioms good'
#print axioms book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.Q27
