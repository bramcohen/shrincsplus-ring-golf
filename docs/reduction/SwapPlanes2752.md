# Hot blocks, pin weights, small planes and header tickets

Follow the SwapMap order on the batch stack. Include the missing
179-byte planeRows addition at 0829321d1 with the first two planes.
It is shared with the four after HeaderTickets.

## Hot windows

At c321d5cdb the only new fact needed for the unchanged window
proofs is

```lean
theorem hotWords : Sign.image.code = unpack 32 3322 packed
```

The packing fold at each step gives a low word and a multiple of
2^32 from the remaining words. Since each low word is below that
radix, division and remainder recover the tail and head. Induction
and the known length give the equation. The code field already
matched the old packed integer in the section audit. Reuse
hotWords at all 22 offsets in codeWindow and retain the run proofs.

## Pin weights

For heights one through eight use a3a956713. At height eight

```lean
theorem check8 : check 8 weights8
```

The proposal traverses rows in descending order. For a terminal
endpoint it stores denom, otherwise the ceiling of the proposed
mass divided by four. For mass M, 4*((M+3)/4) ≥ M by Euclidean
division. This explains the proposal but cannot justify a packed
read without a width bound. Instead expand check on the finished
integer. Decide the initial safety assertion and split on the
finite row index. In each case decide the safety predicates for
all columns using the actual readWeight. This also checks the
boundary clause and any effects of packing. Keep all eight proofs.

## Small planes

```lean
def planeRows (u b L t : Nat) : List (List Nat) :=
  (List.range L).map fun x => (List.range L).map fun y =>
    if max x y = L-1 ∨ x+y ≤ t then packedPlane u b L x y else 0
```

For x,y below L, indexing the two maps selects the specified
coordinates because range has value i at index i. Outside the
square the outer default is empty or the inner default is zero,
so both cases yield zero. Compared each old explicit branch,
including both arguments to packedPlane, with the indicated sets.

| Plane | u | b | L | t | Branches |
|---|---:|---:|---:|---:|---:|
| 4 | 16 | 2 | 10 | 12 | 90 |
| 5 | 16 | 8 | 9 | 12 | 78 |
| 0 | 16 | 0 | 9 | 8 | 60 |
| 3 | 64 | 1 | 8 | 9 | 58 |
| 2 | 32 | 1 | 8 | 9 | 58 |
| 1 | 16 | 1 | 8 | 9 | 58 |

All 402 branches agree. Recheck both the plane and replay callers.

## Header tickets

Use fe02e3c46 with the existing codec. The middle certificate is

```lean
theorem checks {q : ℕ} (lo : 16 ≤ q) (hi : q ≤ 78) :
    computed q = rates.getD q []
```

For each of 49 lanes the stored difference modulo 512 added to
its previous digit gives the new digit modulo 512. Induct over
63 rows starting at zero. The restored digits fit nine bits so
the shifted sums pack without overlap. Split the middle range
into the 63 kernel equalities. Since rates is now generated from
computed, this alone would also hold if both used the wrong
tilts. Independently evaluated the integer price formulas on the
original tilts and matched all 189 middle entries. The generator
verifies all restored tilt words, the 16 zero rows and the 20
avoidance rows. Reproduced source SHA-256 is
bc98016da94b990393fb7f54dd4045d5014c00ba50145316761411b2cd60fe74.

## Isolated S25 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Alias29HeaderTickets group.
The reference change is b024576b1. Keep unrelated suppliers at
the parent revision. Probe the 41 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.

This isolated branch needs ImageStreamCodec2752 from e9a856d60.
Charge its 2640 bytes here. Share that charge once on a combined
branch. The decoder is unchanged and the generator can check the
selected stream separately. Retain the original caller statements.
