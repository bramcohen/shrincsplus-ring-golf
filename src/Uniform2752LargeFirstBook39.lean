import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q39
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x13d013d013d013d013c013c013c013c013c013c013c013c013c013c013b013a013901390138013701370137013601360136013501330130012c012801240120011c011c0117011501140112010800f600dc00bd009a0075004e0027
def d : ℕ := 0x13d013d013d013d013d013c013c013c013c013c013c013c013c013c013c013b013a013901390138013701370137013601360136013501330130012c012801240120011c011c0117011501140112010800f600dc00bd009a00750000
noncomputable def xs := stream 39 cap39 u d (eval% unpackHeights 0x18db3d2071b67a40e36cf481c6d9e90385b3d2072b27a40e564f481cac9e9039593d2071b67a40e36cf481c6c77a40e363bd2071b1de903858ef481c2d9e9038d8f52072b1e75038d8f3a81c6c79d40e36bd481c6d7a90385b3d2071b67a40e363bae81bed775d037d8f4e81bac7a740dd6b3c81badaa40d83eaed206b1f67690350fb3bca06c1f5dddd402fe51f720f947de4031e91f28f987ddd00cfb07d03e41f78035ef1f38f947d40dfb07cc3ee21cf48f907d43be41f743dee87fd7)

def K := bookCaps 39 cap39 u d
def C : ℕ → ℕ
  | 2 => 433
  | 3 => 589
  | 4 => 901
  | 5 => 1524
  | 6 => 2771
  | _ => 0

theorem scans_ok : good 39 cap39 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 39)) : Caps p K :=
  bookCaps_caps p valid39 (stream_book scans_ok)
theorem fits : checkWindows K C 39 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q39
