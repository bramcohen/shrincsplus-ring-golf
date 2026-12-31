import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q44
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x18401840184018401830183018301830183018201820182018201810180017f017e017d017c017b017a017901780177017501730170016c0166016001590153014f014e014801440142013d0131011a00fb00d600ae00840058002c
def d : ℕ := 0x184018401840184018401830183018301830183018201820182018201810180017f017e017d017c017b017a017901780177017501730170016c0166016001590153014f014e014801440142013d0131011a00fb00d600ae00840000
noncomputable def xs := stream 44 cap44 u d (eval% unpackHeights 0xdac77a40ed63bd2076b1de903b58ef481d6c77a40ed63bd2076b1de903b58ef481dac77a40eb63bd2076b1de903b58ef481dac77a40e96bbd2075b1de903ad8ef481d6d9e903adb3d2075b67a40eb63bd2075b1de903a5aef481d2c720fcc074b1c83f301cec7776039db3d4072b1dea03958f540713f9ea0380f8cbb01b87d6a60370fb3cc81bc7d883eba81c07c720fbba805fcc3e51f28f947de4031eb1f28f987c83f4019f78fa07ca3ef006be03e81f20fc81bf78f947c83e21cf48f907d43be51f90f7c87fd7)

def K := bookCaps 44 cap44 u d
def C : ℕ → ℕ
  | 2 => 518
  | 3 => 694
  | 4 => 1045
  | 5 => 1748
  | 6 => 3155
  | _ => 0

theorem scans_ok : good 44 cap44 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 44)) : Caps p K :=
  bookCaps_caps p valid44 (stream_book scans_ok)
theorem fits : checkWindows K C 44 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q44
