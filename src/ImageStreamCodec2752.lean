import Mathlib.Tactic.Eval
namespace Alias29.Streams

theorem copy_index {d p i : Nat} (positive : 0 < d) (past : d ≤ p) :
    p + i - d < p + i ∧ p + i - d = p - d + i := by omega
#print axioms copy_index

theorem short_fields (k d : Nat) (a : 2 ≤ k) (b : k ≤ 25)
    (c : 1 ≤ d) (e : d ≤ 1024) :
    let t := 32 + 4 * (k-2) + (d-1) / 256
    32 ≤ t ∧ t < 128 ∧ (t-32) / 4 + 2 = k ∧
      256 * (t % 4) + (d-1) % 256 + 1 = d := by
  dsimp
  omega
#print axioms short_fields

private def digits : Array Nat := Id.run do
  let s := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~".toUTF8
  let mut t := Array.replicate 256 85
  for i in [:s.size] do
    t := t.set! s[i]!.toNat i
  return t

private def un85 (s : String) : ByteArray := Id.run do
  let src := s.toUTF8
  let mut out := ByteArray.empty
  for i in [:(src.size+4)/5] do
    let n := min 5 (src.size-5*i)
    if n == 1 then return ByteArray.empty
    let mut w := 0
    for j in [:5] do
      let d := if j<n then digits[src[5*i+j]!.toNat]! else 84
      if d ≥ 85 then return ByteArray.empty
      w := w*85+d
    if w ≥ 2^32 then return ByteArray.empty
    for j in [:(n-1)] do
      out := out.push (w >>> (8*(3-j))).toUInt8
  return out

private def inflate (src : ByteArray) (limit : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  for _ in [:src.size] do
    if pos ≥ src.size then break
    let t := src[pos]!.toNat
    pos := pos+1
    if t < 128 then
      if pos+t+1 > src.size then return ByteArray.empty
      for j in [:(t+1)] do
        out := out.push src[pos+j]!
      pos := pos+t+1
    else
      if pos+2 > src.size then return ByteArray.empty
      let d := 256*src[pos]!.toNat + src[pos+1]!.toNat
      pos := pos+2
      if d == 0 || d > out.size then return ByteArray.empty
      for _ in [:(t-125)] do
        let x := out[out.size-d]!
        out := out.push x
    if out.size > limit then return ByteArray.empty
  if out.size != limit then return ByteArray.empty
  return out

private def inflateShort (src : ByteArray) (limit : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  for _ in [:src.size] do
    if pos ≥ src.size then break
    let t := src[pos]!.toNat
    pos := pos+1
    if t < 32 then
      if pos+t+1 > src.size then return ByteArray.empty
      for j in [:(t+1)] do
        out := out.push src[pos+j]!
      pos := pos+t+1
    else
      let size := if t < 128 then 1 else 2
      if pos+size > src.size then return ByteArray.empty
      let d := if t < 128 then 256*(t%4) + src[pos]!.toNat + 1
        else 256*src[pos]!.toNat + src[pos+1]!.toNat
      let n := if t < 128 then (t-32)/4 + 2 else t-125
      pos := pos+size
      if d == 0 || d > out.size then return ByteArray.empty
      for _ in [:n] do
        let x := out[out.size-d]!
        out := out.push x
    if out.size > limit then return ByteArray.empty
  if out.size != limit then return ByteArray.empty
  return out

private def unpack (bytes : ByteArray) (lengths : List Nat) : List Nat := Id.run do
  if bytes.size != lengths.sum then return []
  let mut offset := 0
  let mut result := []
  for n in lengths do
    let mut v : Nat := 0
    for j in [:n] do
      v := (v <<< 8) + bytes[offset+n-1-j]!.toNat
    result := v :: result
    offset := offset+n
  return result.reverse

def decode (s : String) (lengths : List Nat) : List Nat :=
  unpack (inflate (un85 s) lengths.sum) lengths

def decodeShort (s : String) (lengths : List Nat) : List Nat :=
  unpack (inflateShort (un85 s) lengths.sum) lengths

/-- Reassemble a packed table page from byte or bit planes. Difference mode uses
    addition modulo the cell width. XOR mode uses the previous decoded cell. -/
def decodePlanes (s : String) (count width unit mode : Nat) : Nat := Id.run do
  if count = 0 ∨ 256 < count ∨ width = 0 ∨ 180 < width ∨
      (unit ≠ 1 ∧ unit ≠ 8) ∨ 2 < mode then
    return 0
  let stride := if unit = 8 then count else (count + 7) / 8
  let planes := (width + unit - 1) / unit
  let size := planes * stride
  let bytes := inflateShort (un85 s) size
  if bytes.size ≠ size then return 0
  let modulus := 2^width
  let mut previous := 0
  let mut result := 0
  for i in [:count] do
    let mut cell := 0
    for plane in [:planes] do
      let base := plane * stride
      let digit := if unit = 8 then bytes[base + i]!.toNat
        else (bytes[base + i / 8]!.toNat >>> (i % 8)) &&& 1
      cell := cell + (digit <<< (unit * plane))
    let restored := if mode = 1 then (cell + previous) % modulus
      else if mode = 2 then cell ^^^ previous else cell
    previous := restored
    result := result + (restored <<< (width * i))
  return result

#print axioms decodePlanes

end Alias29.Streams
