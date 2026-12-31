import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q42
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x166016601650165016501650165016501650165016401640164016401630163016201610160015f015e015e015d015d015c015a01570153014e01490143013e013a013901340131012f012b011f010b00ee00cc00a6007e0054002a
def d : ℕ := 0x1660166016601650165016501650165016501650165016401640164016401630163016201610160015f015e015e015d015d015c015a01570153014e01490143013e013a013901340131012f012b011f010b00ee00cc00a6007e0000
noncomputable def xs := stream 42 cap42 u d (eval% unpackHeights 0x34b1e7603a58f3b01cec79d80e96cf301d2d9e603a5b3cc074b67980e96cf301d2da7603a58f3b01cad79d80e963bcc074b1e7603a58f3b01cec79d80e963cec073b1e76039d8ef301cec77980e763bcc073b1de6039db107e60395b3bb01ced9dd80e56441f760385b107ea03858ef501c2c9ea038594ec070b59d80dc3e35481b87c9e940da3ecef281b87d883eeea017f38f907c83e51f7900c7ac7ca3e61f774033ee1f40f907de00d7c07ce3e41f9037ec1f38fb8873d43e41f50ef947e43dee87fd7)

def K := bookCaps 42 cap42 u d
def C : ℕ → ℕ
  | 2 => 482
  | 3 => 650
  | 4 => 986
  | 5 => 1657
  | 6 => 3001
  | _ => 0

theorem scans_ok : good 42 cap42 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 42)) : Caps p K :=
  bookCaps_caps p valid42 (stream_book scans_ok)
theorem fits : checkWindows K C 42 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q42
