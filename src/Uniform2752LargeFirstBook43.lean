import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q43
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x174017401740174017301730173017301730173017301720172017201710170016f016e016d016c016c016b016a0169016801660163015f01590154014e014901450144013f013b013801340127011200f400d100aa00810056002b
def d : ℕ := 0x1740174017401740174017301730173017301730173017301720172017201710170016f016e016d016c016c016b016a0169016801660163015f01590154014e014901450144013f013b013801340127011200f400d100aa00810000
noncomputable def xs := stream 43 cap43 u d (eval% unpackHeights 0x1b593cc076b27980eb6cf301d6c77980e963bcc075b5d7603adaebb01d6da7603adb4ec075b1e7603ad8f3b01d2c7aa03adb4ec075b69d80e963d501d2da7603ad94ec074b69d80e96d3b01d2da7603ad8f3b01d2c9dd80e87eeeec073b1dea039d8ef501c6d77a80e363bd4071b27a80df6aeec071b6a60378f8bb481bc7c9d750370f8ef3a81b87d720fbba805fce3e41f28f947de4031e91f30f9c7de8033ed1f40f947de00d7c07d03e41f9037ed1f30fb8873d43e41f50ef947e43dee87fd7)

def K := bookCaps 43 cap43 u d
def C : ℕ → ℕ
  | 2 => 499
  | 3 => 671
  | 4 => 1015
  | 5 => 1702
  | 6 => 3077
  | _ => 0

theorem scans_ok : good 43 cap43 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 43)) : Caps p K :=
  bookCaps_caps p valid43 (stream_book scans_ok)
theorem fits : checkWindows K C 43 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q43
