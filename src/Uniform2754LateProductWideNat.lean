import Lean.Elab.Term
namespace WideNat
open Lean Elab Term

private partial def parse (bytes : ByteArray) (a b : Nat) : Option Nat := do
  if b - a ≤ 512 then
    let s ← String.fromUTF8? (bytes.extract a b)
    Syntax.decodeNatLitVal? ("0x" ++ s)
  else
    let m := (a+b)/2
    let x ← parse bytes a m
    let y ← parse bytes m b
    return (x <<< (4*(b-m))) + y

elab "wideHex " s:num : term => do
  let some str := s.raw.isLit? numLitKind | throwError "expected numeral"
  unless str.startsWith "0x" && !str.contains '_' do throwError "expected plain hexadecimal"
  let some x := parse str.toUTF8 2 str.utf8ByteSize | throwError "bad digits"
  return mkNatLit x
end WideNat
