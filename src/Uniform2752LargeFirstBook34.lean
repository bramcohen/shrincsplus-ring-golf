import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q34
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x10001000100010001000100010001000100010001000100010000ff00fe00fe00fe00fe00fd00fd00fd00fd00fd00fc00fc00fc00fb00fa00f700f500f200ef00ec00ed00ea00e800e700e700e000d300be00a40086006600440022
def d : ℕ := 0x100010001000100010001000100010001000100010001000100010000ff00fe00fe00fe00fe00fd00fd00fd00fd00fd00fc00fc00fc00fb00fa00f700f500f200ef00ec00ed00ea00e800e700e700e000d300be00a4008600660000
noncomputable def xs := stream 34 cap34 u d (eval% unpackHeights 0x2db69d40db6d3a81b6da75036db4ea06db69d40db6d3a81b6c79d40db63cea06db1e75036d8f3a81b6c79d40db64eea06db2775036593d206cb69d40db6d3a81b6da75036db4ea06cb69d40dd653a81b6da75036d8f3a81b6c79d40d76bcea06db1e75036d93d206cb1ea40d963d421aadaa10d63e332a1a47d6954340fb4ca8671f5da54350fa907ea102feee41f20fbaa063ca3e41f30fbca067d03e71f20fba81af60f9c7c83f206fd43e61fa039e91f790ef947e43dee87fd7)

def K := bookCaps 34 cap34 u d
def C : ℕ → ℕ
  | 2 => 358
  | 3 => 494
  | 4 => 765
  | 5 => 1308
  | 6 => 2396
  | _ => 0

theorem scans_ok : good 34 cap34 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 34)) : Caps p K :=
  bookCaps_caps p valid34 (stream_book scans_ok)
theorem fits : checkWindows K C 34 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q34
