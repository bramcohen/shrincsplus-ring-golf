import Uniform2754LightNpos

/-! UNTESTED. Init-only closed form of the width weights. `widthScale i = npos i * unitCap i * 10^6 / 2^200`
with `unitCap i = acc * 2^127 * slots i / Zm`, where `acc` and `Zm` are explicit naturals. Here
`widthNum i` is the numerator `nposFixed i * accNum * 2^127 * slotNum i * 10^6` and `widthDen` the common
denominator `2^256 * 29 * Zm * 2^200`; `widthPair i` is the pair reduced by their gcd, which is the
numerator and denominator of the reduced rational. No `sorry`. -/
namespace Uniform2754.LightWidthFactors
open Uniform2754.LightNpos

def zTop : Nat := 2^18 * (5*960 + 6*(992-960)) * (5*312 + 6*(412-312))

def zLow : Nat := zTop - (36*614407 + 512*36*82 + 512*(5*960 + 6*(992-960))*6*2)

def baseCount : Nat := 39*135*255*255*255

def accNum : Nat := 2^81 * baseCount * 255^12 * ((2^62 / 255^6) * 4002)

def slotNum (i : Nat) : Nat := if i = 0 then 745 else if i = 1 then 820 else 828

def widthNum (i : Nat) : Nat := nposFixed i * (accNum * 2^127 * slotNum i) * 10^6

def widthDen : Nat := 2^256 * 29 * zLow * 2^200

def widthGcd (i : Nat) : Nat := Nat.gcd (widthNum i) widthDen

def widthPair (i : Nat) : Nat × Nat := (widthNum i / widthGcd i, widthDen / widthGcd i)

theorem widthDen_pos : 0 < widthDen := by decide +kernel

#print axioms widthDen_pos
end Uniform2754.LightWidthFactors
