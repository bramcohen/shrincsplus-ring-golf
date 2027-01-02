import Mathlib.Tactic.Eval

namespace Uniform2754.LateProduct.Fast.Bank

private def directDigits : Array Nat := Id.run do
  let alphabet := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~".toUTF8
  let mut digits := Array.replicate 256 85
  for i in [:alphabet.size] do
    digits := digits.set! alphabet[i]!.toNat i
  return digits

/-- Expand a literal at elaboration time. The ordinary checks consume the resulting Nat. -/
def directWord (w : Nat) (s : String) : Nat := Id.run do
  let bytes := s.toUTF8
  let mut z := 0
  for i in [:bytes.size] do
    z := 85 * z + directDigits[bytes[i]!.toNat]!
  let count := z &&& 1023
  z := z >>> 10
  let mut result := 0
  let mut base := 0
  let mut width := 0
  let mut sparse := false
  for j in [:count] do
    if j % 64 == 0 then
      base := z &&& ((1 <<< w) - 1)
      z := z >>> w
      width := z &&& 31
      sparse := (z &&& 32) != 0
      z := z >>> 6
    if sparse then
      let present := z &&& 1
      z := z >>> 1
      if present == 0 then continue
    let v := z &&& ((1 <<< width) - 1)
    z := z >>> width
    let slot := if v < 2 then v else v + base
    result := result ||| (slot <<< (w*j))
  return result

end Uniform2754.LateProduct.Fast.Bank
