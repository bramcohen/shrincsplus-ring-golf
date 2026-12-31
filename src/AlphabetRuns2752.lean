import Mathlib.Tactic.Eval
namespace Alias29.Alphabet.Runs
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 50000

def keys (c s : Nat) : List Nat :=
  (List.range (c+1)).flatMap fun i =>
    (List.range (c+1)).flatMap fun j =>
      (List.range (c+1)).filterMap fun k =>
        if i+j+k ≤ s ∧ s ≤ i+j+k+c then
          some (i+16*j+256*k+4096*(s-i-j-k))
        else none

def guards : List Nat :=
  (List.range 12).flatMap fun i =>
    (List.range 14).filterMap fun j =>
      if i+j ≤ 22 then some (i+16*j+256*(22-i-j)) else none

def expand (keys : List Nat) (m : Nat) : List Nat :=
  keys.zipIdx.flatMap fun p => List.replicate ((m >>> (3*p.2)) % 8) p.1

def packWords (xs : List Nat) : Nat :=
  xs.foldr (fun x a => x + (a <<< 16)) 0

def top : Nat := (eval% packWords (expand (keys 7 8) 0x49124da28a29144948244125128a41101100a2922514824024004800124924a24894094012800522000e245152469148948929145a48a51145291229c))
def second : Nat := (eval% packWords (expand (keys 6 9) 0x49248a48a44a48a29125224924924a28945244924924928925224949229124924924925224a48925249228925224928925248949229149128928945224a49125228a249))
def middle : Nat := (eval% packWords (expand (keys 8 12) 0x12492392491c9248e49247249239248e492472492392491c9248e492392491c9248e492472492392491c92472492392491c9248e492472491c9248e492472492392491c9248e492392491c9248e49247249239248e492472492392491c9248e492472491c9248e492472492392491c92472492392491c9248e49247249239248e492472492392491c9248e4923))
def last : Nat := (eval% packWords (expand (keys 7 12) 0x1f7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6fbefb7df7dbefbedf7df6))
def guard : Nat := (eval% packWords (expand guards 0x36910000036922400002da49100001a49248800049249244001249249224049249249224a49249249204a4924db6c005249b6db0002924db6c00014926dc))
end Alias29.Alphabet.Runs
