import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q41
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x157015701570156015601560156015601560156015601560155015501550154015401530152015101510150014f014f014e014d014a01470143013e0138013401300130012a0127012601230118010400e800c700a2007b00520029
def d : ℕ := 0x1570157015701570156015601560156015601560156015601560155015501550154015401530152015101510150014f014f014e014d014a01470143013e0138013401300130012a0127012601230118010400e800c700a2007b0000
noncomputable def xs := stream 41 cap41 u d (eval% unpackHeights 0x19db3d2073b67a40e76cf481cad9e9039db3d2073b67a40e76cf481ced9e9039db3d2073b67a40e76cf481ced9e90395b3d2073b67a40e76cf481cad9e603a593d2072b67a40e56baf2072b5d79039daebc81c6d79e40e36bcf2073b2779039593bb01c6d9dd80df6ceec070b2776038594ec06e1f1aa40da3e35481b87daa50360fb107da40dc3ebbbd2017f20f947ca3e41f7900c7a87c83e71f774033ee1f38f947de00d7bc7d03e41f9037ec1f38fb8873d23e41f50ef947e43dee87fd7)

def K := bookCaps 41 cap41 u d
def C : ℕ → ℕ
  | 2 => 465
  | 3 => 628
  | 4 => 956
  | 5 => 1612
  | 6 => 2923
  | _ => 0

theorem scans_ok : good 41 cap41 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 41)) : Caps p K :=
  bookCaps_caps p valid41 (stream_book scans_ok)
theorem fits : checkWindows K C 41 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q41
