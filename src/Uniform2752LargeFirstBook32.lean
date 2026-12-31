import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q32
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0xea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e900e900e900e800e800e800e800e800e800e800e700e600e400e100df00dc00da00db00d800d600d600d600d100c500b2009a007e006000400020
def d : ℕ := 0xea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e900e900e900e800e800e800e800e800e800e800e700e600e400e100df00dc00da00db00d800d600d600d600d100c500b2009a007e00600000
noncomputable def xs := stream 32 cap32 u d (eval% unpackHeights 0x155af4a86ab5e950d56bd2a1aad7a54355af4a86ab5e950d56bd2a1aad7a54355af4a86ab5e950d56bd2a1aad7a54355af4a86ab5e950d56bd2a1aad7a5434daf4a86bb6a54350f8d4a869b5e950d76d4a86ab5e950d56bd2a1aad7a54355aebaa1aada754345af3aa1a6d75d50d03e0ebaa19c7c6a54340fab4a8661f6a550cc3ecf488671f5dde440bf841f28fbbaa063dca3e61f7540cfa07ce3e41f940d7b07cc3ef206fd63e51fa039e81f790ef947e43dee87fd7)

def K := bookCaps 32 cap32 u d
def C : ℕ → ℕ
  | 2 => 330
  | 3 => 458
  | 4 => 714
  | 5 => 1226
  | 6 => 2250
  | _ => 0

theorem scans_ok : good 32 cap32 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 32)) : Caps p K :=
  bookCaps_caps p valid32 (stream_book scans_ok)
theorem fits : checkWindows K C 32 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q32
