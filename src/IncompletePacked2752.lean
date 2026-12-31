import Mathlib.Tactic.Eval

namespace IncompletePacked2752
set_option autoImplicit false

def rows (n w keys bank : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let k := (keys >>> (w*i)) % (2^w)
    ((bank >>> (192*k)) % (2^192)) + (acc <<< 192)) 0

def pairs (n : Nat) (cache : Bool) (word : Nat) : Nat := Id.run do
  let mut rest := word
  let mut key := 0
  let mut ans := 0
  let mut data := 0
  for i in [:n] do
    let t := rest % 8
    rest := rest >>> 3
    let bits := 4*(rest%8+1)
    key := key + [8,1,4,16,248,2,24].getD t ((rest >>> 3) % (2^bits))
    if t = 7 then rest := rest >>> (3+bits)
    if cache then
      let w := 8*(rest%16)
      let z := (rest >>> 4) % (2^w)
      ans := if z%2 = 0 then ans+z/2 else ans-(z+1)/2
      rest := rest >>> (4+w)
    else
      ans := rest % (2^48)
      rest := rest >>> 48
    data := data + ((ans + (key <<< 96)) <<< (128*i))
  return data

end IncompletePacked2752
