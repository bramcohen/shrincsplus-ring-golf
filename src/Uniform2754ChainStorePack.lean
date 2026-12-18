import Lean.Elab.ElabRules
import Lean.Elab.Term

/-! Lossless source encoding of the compact archive. Both elaborators
emit a single Nat literal. No decompressor enters the price computation. -/
namespace Uniform2754.ChainCompact.StorePack
open Lean Elab Term

/-- Nine base-88 digits per 58 bits. Skip hyphen, slash and backslash to
avoid comment delimiters and string escapes.
A leading one marks the end of the low-to-high bit stream. -/
private def bits (s : String) : Option Nat := do
  let mut out := 0
  let mut v := 0
  let mut n := 0
  let bytes := s.toUTF8
  for j in [:bytes.size] do
    let i := bytes[j]!.toNat
    guard (35 ≤ i && i ≤ 125 && i != 45 && i != 47 && i != 92)
    v := v*88 + (if i < 45 then i-35 else if i < 47 then i-36
                  else if i < 92 then i-37 else i-38)
    n := n+1
    if n = 9 then
      guard (v < 2^58)
      out := (out <<< 58) + v
      v := 0
      n := 0
  guard (n = 0 && out != 0)
  return out

/-- Zero, offset only, or both scalars and a slot. Nonzero significands
start with a one. Exponent differences outside [-2,12] use a full byte. -/
private def tags (s : String) : Option Nat := do
  let mut buf ← bits s
  let mut out := 0
  for _ in [:512] do
    if buf = 1 then break
    out := out <<< 53
    let h := buf &&& 0x7fffffffffffff
    if h % 2 = 0 then
      buf := buf >>> 1
    else
      let a := (h >>> 2) &&& 524287
      let e := a >>> 11
      let low := if a = 0 then 0 else (e <<< 12) + 2048 + (a &&& 2047)
      out := out + (1 <<< 52) + low
      if h % 4 = 1 then
        buf := buf >>> 21
      else
        let diff := (h >>> 43) &&& 15
        let exp := if diff = 15 then h >>> 47 else e+diff-2
        let high := (exp <<< 12) + 2048 + ((h >>> 21) &&& 2047)
        out := out + (high <<< 20) + (((h >>> 32) &&& 2047) <<< 40)
        buf := buf >>> (if diff = 15 then 55 else 47)
  guard (buf = 1)
  return out

/-- Every shape decreases from 2^20 to 0. Read its 48 gaps in reverse,
four at a time, and rebuild the exact 49 lanes of 21 bits. -/
private def shapes (s : String) : Option Nat := do
  let mut buf ← bits s
  let mut out := 0
  for _ in [:64] do
    if buf = 1 then break
    let mut shape := 0
    let mut lane := 0
    for _ in [:12] do
      let w := buf &&& 31
      guard (w ≤ 21)
      let n := 4*w+5
      let mut group := (buf &&& ((1 <<< n)-1)) >>> 5
      buf := buf >>> n
      let mask := (1 <<< w)-1
      for _ in [:4] do
        lane := lane + (group &&& mask)
        shape := (shape <<< 21) + lane
        group := group >>> w
    guard (lane = 2^20)
    out := (out <<< 1029) + shape
  guard (buf = 1)
  return out

elab "ctags%" s:str : term => do
  let some x := tags s.getString | throwError "invalid packed tags"
  return mkRawNatLit x

elab "cshapes%" s:str : term => do
  let some x := shapes s.getString | throwError "invalid packed shapes"
  return mkRawNatLit x

end Uniform2754.ChainCompact.StorePack
