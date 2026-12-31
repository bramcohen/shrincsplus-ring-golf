# Check the five ordered word streams by literal equality

Retain Alias29Alphabet as the reference supplier. In namespace
Alias29.Alphabet.Runs form the ordinary keys in increasing i,j,k
order, each coordinate in 0..c. Include i+16*j+256*k+4096*(s−i−j−k)
if i+j+k≤s and s≤i+j+k+c. For guard use increasing i<12 and j<14
and include i+16*j+256*(22−i−j) if i+j≤22. Each key uniquely
recovers its generating coordinates by reading its low nibbles.

```lean
def expand (keys : List Nat) (m : Nat) : List Nat :=
  keys.zipIdx.flatMap fun p => List.replicate ((m >>> (3*p.2)) % 8) p.1

def packWords (xs : List Nat) : Nat :=
  xs.foldr (fun x a => x + (a <<< 16)) 0

theorem read_head (x : Nat) (xs : List Nat) (h : x < 65536) :
    word (packWords (x::xs)) 0 = x

theorem read_tail (x : Nat) (xs : List Nat) (h : x < 65536) (j : Nat) :
    word (packWords (x::xs)) (j+1) = word (packWords xs) j

theorem top_eq : top = Alias29.Alphabet.top
theorem second_eq : second = Alias29.Alphabet.second
theorem middle_eq : middle = Alias29.Alphabet.middle
theorem last_eq : last = Alias29.Alphabet.last
theorem guard_eq : guard = Alias29.Alphabet.guard
```

For the first equation expand one fold step and reduce modulo 65536.
For the second split division by 2^(16*(j+1)) into division by
65536 and then by 2^(16*j). The first quotient is packWords xs
because the addend x is strictly below the divisor. The final
remainder is the requested word.

For each name let its local definition be the evaluated packing of
the expanded keys using the three-bit multiplicities of the reference.
Use the five parameters (7,8), (6,9), (8,12), (7,12) and guard.
Check equality of each whole integer by reflexivity. All original
validity and total proofs remain available. The producer must also
check the five lengths 255,255,1445,2025,255 independently because
appending a zero high word preserves the integer. The generator starts
from the pinned literal file, checks every position and verifies
the compact input constants in the Lean source.
