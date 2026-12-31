import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q45
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x1940193019301930193019201920192019201920191019101910190018f018e018c018b018a0189018801870186018501830181017d01770171016b0165015f015a01590153014f014c014701390121010100db00b20087005a002d
def d : ℕ := 0x19501940193019301930193019201920192019201920191019101910190018f018e018c018b018a0189018801870186018501830181017d01770171016b0165015f015a01590153014f014c014701390121010100db00b200870000
noncomputable def xs := stream 45 cap45 u d (eval% unpackHeights 0xdac77a40ed63bd2077b1e7903bd8f3c81dec79e40ed63cf2077b1e7903bd8f3c81dec79e40ef63cf2076b1e7903bd8f3c81dec79e40ed63cf2076b1e7903b593bc81d6d5de40ed63bd2076b1de903adaef481d6d77a40eb6c41fa40eb63bbc81d6c777903a58eef2074b1dde40e563bbc81c6c9de40e564f301c87c26a038dd5301bc7d483ed206e1f5dea40e03ec51f7a402fe51f38f907cc3ef2018f58f987ce3ef4019f78fa07ca3ef006be23e81f20fc81bf68f987c83e21cf48f907d43be51f90f7c87fd7)

def K := bookCaps 45 cap45 u d
def C : ℕ → ℕ
  | 2 => 536
  | 3 => 716
  | 4 => 1075
  | 5 => 1794
  | 6 => 3233
  | _ => 0

theorem scans_ok : good 45 cap45 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 45)) : Caps p K :=
  bookCaps_caps p valid45 (stream_book scans_ok)
theorem fits : checkWindows K C 45 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q45
