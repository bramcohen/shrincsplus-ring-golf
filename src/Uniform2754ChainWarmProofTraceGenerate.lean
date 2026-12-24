import Alias29Alphabet
import Uniform2754ChainWarmProofTraceCore
import Lean.Elab.Term
import Std.Data.HashMap

/-! Generate the warm trace books from Alias29Alphabet, following
generators/Uniform2754ChainRimHistGen.py and Uniform2754ChainWarmProofTraceTile.py.
Only the data is generated. TraceLink compares it to the checked catalogues,
and the slice modules still verify their rows by kernel reduction. -/
namespace WarmCore.Generate
open Lean

/-- Inclusive prefix sums on the four hexadecimal digits, counting repeated words. -/
private def grid (words : Array Nat) : Array Nat := Id.run do
  let mut a := Array.replicate 65536 0
  for w in words do
    let v := a[w]! + 1
    a := a.set! w v
  for axis in [:4] do
    let stride := 16^axis
    for i in [stride:65536] do
      if i / stride % 16 != 0 then
        let v := a[i]! + a[i-stride]!
        a := a.set! i v
  return a

/-- Count words strictly below w in the coordinates selected by each mask.
An unselected coordinate uses the full range, including digit 15. -/
private def ranks (a : Array Nat) (w : Nat) : Array Nat := Id.run do
  let mut f := #[]
  for mask in [:16] do
    let mut idx := 0
    let mut empty := false
    for i in [:4] do
      let d := Alias29.Alphabet.digit w i
      if mask.testBit i then
        if d == 0 then empty := true
        idx := idx + (d-1) * 16^i
      else
        idx := idx + 15 * 16^i
    f := f.push (if empty then 0 else a[idx]!)
  return f

private def entrants (f : Array Nat) (m n start : Nat) : Nat × Nat := Id.run do
  let mut stop := 0
  let mut carry := 0
  for i in [start:4] do
    unless m.testBit i do stop := stop + 16 * f[0]!
    stop := stop + n * 16 * f[m &&& (1 <<< i)]!
    for j in [i+1:5] do
      unless m.testBit j do
        let z := f[m &&& ((1 <<< j) - (2 <<< i))]!
        if j == 4 then carry := carry + (2 <<< i) * z
        else stop := stop + ((16 >>> j) <<< i) * z
  return (stop, carry)

/-- Six 20-bit lanes per row: left, rank, stop/carry and short stop/carry. -/
private def row (f : Array Nat) (m n start : Nat) : Except String Nat := do
  let mut left := 0
  for i in [:4] do
    unless m.testBit i do
      left := left + (8 >>> i) * f[m &&& ((1 <<< i)-1)]!
  let (s,c) := entrants f m n start
  let (t,d) := entrants f m n (max start 2)
  if left + f[m]! + s + c + t + d > 620000 then throw "row exceeds the catalogue bound"
  return left + (f[m]! <<< 20) + (s <<< 40) + (c <<< 60) + (t <<< 80) + (d <<< 100)

/-- Assign row numbers in first-occurrence order. Each frequency fits in
11 bits because even the largest alphabet has only 2025 words. -/
private def histogram (fs : Array (Array Nat)) (m n start : Nat) : Except String Bin := do
  let mut tags : Std.HashMap Nat Nat := {}
  let mut rows := 0
  let mut freq := 0
  for f in fs do
    let code ← row f m n start
    let i := tags.getD code tags.size
    if i == tags.size then
      tags := tags.insert code i
      rows := rows + (code <<< (120*i))
    freq := freq + (1 <<< (11*i))
  return ⟨rows, freq, tags.size⟩

private def put (m : Nat) (bin : Bin) (next : Book) : Book :=
  fun i => if i.val = m then bin else next i

private def constant (bin : Bin) : Book := fun _ => bin

elab "warmBook% " width:num band:num phase:num : term => do
  let (u,b,n) := (width.getNat, band.getNat, phase.getNat)
  let (alphabet,count,start) ←
    match b, u, n with
    | 1, 16, 0 | 1, 16, 2 => pure (Alias29.Alphabet.second, 255, 3)
    | 1, 32, 0 | 1, 32, 2 => pure (Alias29.Alphabet.second, 255, 2)
    | 1, 64, 0 | 1, 64, 2 => pure (Alias29.Alphabet.second, 255, 1)
    | 7, 16, 0 | 7, 16, 2 => pure (Alias29.Alphabet.middle, 1445, 0)
    | 8, 16, 1 => pure (Alias29.Alphabet.last, 2025, 0)
    | _, _, _ => throwError "unsupported warm book ({u}, {b}, {n})"
  let words := (Array.range count).map (Alias29.Alphabet.word alphabet)
  let fs := words.map (ranks (grid words))
  let mut book := none
  for j in [:16] do
    let m := 15-j
    match histogram fs m n start with
    | .error msg => throwError "{msg}"
    | .ok bin =>
      let value := mkApp3 (mkConst ``Bin.mk) (mkRawNatLit bin.rows)
        (mkRawNatLit bin.freq) (mkRawNatLit bin.size)
      book := some (match book with
        | none => mkApp (mkConst ``constant) value
        | some next => mkApp3 (mkConst ``put) (mkRawNatLit m) value next)
  let some result := book | throwError "empty warm book"
  return result

end WarmCore.Generate
