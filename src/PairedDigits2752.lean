import Mathlib.Tactic.Eval

namespace Alias29.PairedDigits

private def digits : Array Nat := Id.run do
  let alphabet := "!#$%&'()*+,./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^_abcdefghijklmnopqrstuvwxyz{|}~".toUTF8
  let mut result := Array.replicate 256 90
  for i in [:alphabet.size] do
    result := result.set! alphabet[i]!.toNat i
  return result

/-- Read length-prefixed radix-90 words at elaboration time. -/
def pairList (s : String) : List Nat := Id.run do
  let b := s.toUTF8
  let mut pos := 0
  let mut xs := []
  for _ in [:b.size] do
    if pos == b.size then break
    let n := digits[b[pos]!.toNat]!
    pos := pos + 1
    let mut x := 0
    for _ in [:n] do
      x := x * 90 + digits[b[pos]!.toNat]!
      pos := pos + 1
    xs := x :: xs
  return xs.reverse

def pairNat (width : Nat) (s : String) : Nat :=
  (pairList s).foldr (fun x acc => (acc <<< width) + x) 0

end Alias29.PairedDigits
