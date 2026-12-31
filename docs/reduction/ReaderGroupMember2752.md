# One packed membership test per column request

W21.104 replaces the repeated membership scans within
W21.103. Use the original 12-bit group ID stream. Nothing
about the profile dictionary requires injectivity for the
positive implication used below.

## Indicator

Write R = 4096, H = 2048 and L = 2047. For n IDs use the
low 12n bits for their concatenation in list order. The
following interfaces suffice.

~~~lean
def reps12 (n : Nat) : Nat := (4096^n - 1) / 4095

def contains12 (z n t : Nat) : Bool :=
  let u := reps12 n
  let low := 2047*u
  let high := 2048*u
  let x := z ^^^ (t*u)
  decide (((((x &&& low) + low) ||| x) &&& high) ≠ high)

theorem contains12_iff (z n t : Nat) (ht : t < 4096) :
    contains12 z n t = true ↔
      ∃ i < n, read12 z i = t

theorem profileHit {P : Type} (f : Nat → P) (p : P)
    (z n t : Nat) (ht : t < 4096) (hp : p = f t)
    (hit : contains12 z n t = true) :
    p ∈ (List.range n).map (fun i => f (read12 z i))
~~~

By induction, 4095 times the sum of R^i for i < n is
R^n−1. Thus reps12 n is exactly that sum, including the
empty case. Multiplying by any digit below R replicates it
without carry. For a fixed i < n, bit extensionality on
the twelve positions of read12 shows that XOR, OR and AND
commute with extracting that field. The i-th digit xᵢ
therefore equals the ID XOR t, zero exactly at equality.
The sum (xᵢ AND L)+L is at most 4094, so there is no carry.
Its H bit is set exactly when the low eleven bits of xᵢ
are nonzero. OR with xᵢ includes the original high bit.
Hence the final masked digit is H exactly when xᵢ ≠ 0.
All bits beyond the n digits are removed by high. Equality
to high is equivalent to every digit being H, proving
contains12_iff by negation. The n = 0 output is false.
For profileHit take the witness i, use List.mem_range and
List.mem_map, then substitute its field equality and hp.

## Caller

For g < 3100 use (z,n) = (g,1). Otherwise read the
endpoints a,b of W21.103. Use n = b−a and shift the page
after tag removal right by 12(65+a). Quotient composition
identifies each read12 with the corresponding field of
groupIds. Higher digits need no masking before contains12.
Keep group bounds and endpoint checks for the intended
resource limits. A malformed encoding is never accepted
merely by checking the group number.

At each undeleted path the caller supplies a target
profile p. Obtain its ID t either from the SSC path or
from the full-key-checked zero-deletion slot if that group
is below 3100. Test t < 3100 and p = profOf t once for
this path, independently of all subsequent deletion lookups.
Carry both proofs when enumerating deletion subsets.
For every request keep CS's exact key comparison, static
tests, group bound and histogram obligations. Replace only
the test for p in gP g by contains12. Apply profileHit with
f = profOf and the same p. The group-ID map is precisely
gP. The reverse implication for arbitrary dictionaries
would be false, since distinct IDs can map to equal values.
For example with a constant f and singleton group [1],
p = f 0 belongs to its image while contains12 1 1 0 is
false. A failed fast test can fall back to the original
membership check. Keep the original branch for the SSC
special profile as well.

## Arithmetic replay and sensitivity

Run python3 -I -B docs/reduction/scripts/ReaderGroupMember2752.py.
The 42803 zero-deletion keys give 352211 requests and every
ID belongs to the requested group. The test also rejects
4095 at every request. These are ID checks, with the
independent p = profOf t check still required. The original
column generator in ColumnSlots2752 at fd544f2c9 checks
profile membership, including zero-deletion requests.

The full expansion model of W21.103 charges 5493745 visits.
A first-hit traversal needs only 3171193. Credit just the
latter at 20 μs, or 63.42386 seconds. Charge 80 μs per
packed test and 100 μs per initial profile check, totaling
28.17688 + 4.2803 seconds. Reserve 10.96668 for integration.
Net −20 combined CPU seconds after W21.103, +14000 B,
zero μG. At k = 0.30 the equivalent split is −14 seconds
in elaboration and −6 in replay. No extra pass is priced.
The remaining visit allowance covers uncertainty about
lazy versus full expansion. Pilot small and large groups
before using this sensitivity.
