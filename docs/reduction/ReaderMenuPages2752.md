# Pack the retained menu pages and keep the named dispatch

W21.106 concerns Uniform2752RetainedFrontMenus at 3ebc95883.
It changes the expressions for kofC0 through kofC243 and
keyC0 through keyC46. Preserve those names, their types,
both dispatch trees, kofT, keyT and grpOK. The page
wrappers decode a natural supplied at each old definition.
This is outside the ColGroups file of W21.103.

## Decoding

Use the following helper definitions locally, with the
existing signed menu component.

~~~lean
def idPage (n w : Nat) : List Nat :=
  (List.range n).map fun i => (w >>> (12+12*i)) % 4096

def menuTriple (x : Nat) : Nat × Nat × Int :=
  (2 + x % 4, x / 4 % 64, Int.ofNat (x / 256) - 32)

def menuPage (base n w : Nat) : List (Nat × List (Nat × Nat × Int)) :=
  let edge := fun i => (w >>> (12+9*i)) % 512
  (List.range n).map fun i =>
    let j := base+i
    let h := if j < 231 then 0 else if j < 1658 then 1 else
      if j < 2731 then 2 else if j < 2967 then 3 else 4
    let a := edge i
    let b := edge (i+1)
    (h, (List.range (b-a)).map fun k =>
      menuTriple ((w >>> (597+15*(a+k))) % 32768))

theorem menuTriple_eq (a b d : Nat)
    (ha : a < 4) (hb : b < 64) (hd : d < 128) :
    menuTriple (a + 4*b + 256*d) =
      (2+a, b, Int.ofNat d - 32)
~~~

For each recorded triple (m,b,c), take a = m−2 and d = c+32,
the latter in the integers before converting to Nat. The
observed ranges are 2 through 5, 0 through 36 and −31 through
94 for m,b,c. The theorem follows by successive division with
remainder by 4 then 64. The packed expression is below 32768
by the three bounds. Subtracting 32 in Nat would lose negative
values, for instance d = 1 must give −31.

Pack group key IDs in 12-bit fields. For menus use 65
nine-bit boundaries followed by 15-bit triples. Each page
has at most 426 triples. Boundary zero is zero, later
boundaries are cumulative lengths and unused positions
are zero. The first triple starts at 12+65·9 = 597 after
including a low page tag. Use tags 246 through 489 for ID
pages and 490 through 536 for menus. At each extraction
split the payload at the desired field. Lower fields sum
to less than the divisor, and the upper fields are all
multiples of the modulus after division. This recovers
each boundary and triple exactly. The adjacent-boundary
difference gives the original length. The four thresholds
reproduce the first component at every index, as checked
against all entries. The original final page lengths and
dispatch trees preserve the out-of-range cases.

## Replay and accounting

Run python3 -I -B docs/reduction/scripts/ReaderMenuPages2752.py
in a checkout containing the source blob. The check covers
15582 IDs, 2991 menus and 9878 triples with 231 distinct
values. It checks both balanced trees and every in-page
decode, preserving order and multiplicity. Keep all group,
menu, histogram and rate checks, including grpOK_spec.

| Page family | Original expression B | New expression B |
|---|---:|---:|
| kofC | 86831 | 50358 |
| keyC | 149103 | 44950 |

SHA-256 of new expressions with one LF per page

~~~
3427a64c4e8633ea176cf47e05248d5088187307582ad57e5c879b6b8e041d2c
030dc4e8de87762b6996a1fdbd33fefec914ea4d1b527372e6404aeacb53e49a
~~~

The replacements include the wrapper calls, page sizes,
bases and tagged literals. Reserve 20626 B for shared
definitions, proofs and integration. Net −120000 B on
the 258188 B surviving file in the FullScope extract.
Do not credit if that supplier has already disappeared.

Full traversal at each of the 15582 group checks visits
32626 triples. Twenty additional traversals of the menus
add 197560. At 100 μs per triple, 230186 visits cost
23.0186 seconds. Reserve 16.9814 seconds for ID decoding,
proofs and dispatch. Net +40 combined CPU seconds, zero
μG. A 30% replay share assigns 28 s to elaboration and
12 s to comparator replay. Sharing across calls and repeated
forcing of page lists require a pilot before taking credit.
