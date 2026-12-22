import Lean.Elab.Term

namespace Uniform2754.DirectKernel
open Lean

/-- Decode a list of 128-bit limbs, each written with 39 decimal digits.
Only the resulting natural number appears in the proof term. -/
private partial def readLimbs (s : String) (start n : Nat) : Option Nat := do
  if n = 0 then return 0
  if n = 1 then
    let text := String.Pos.Raw.extract s ⟨start*39⟩ ⟨(start+1)*39⟩
    let w ← text.toNat?
    guard (w < 2^128)
    return w
  let k := n / 2
  let low ← readLimbs s start k
  let high ← readLimbs s (start+k) (n-k)
  return low + (high <<< (128*k))

elab "satLimbs% " s:str : term => do
  let text := s.getString
  unless text.utf8ByteSize % 39 = 0 do throwError "incomplete decimal limb"
  let some v := readLimbs text 0 (text.utf8ByteSize / 39)
    | throwError "invalid decimal limb"
  return mkRawNatLit v

end Uniform2754.DirectKernel
