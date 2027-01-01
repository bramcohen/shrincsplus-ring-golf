# Paged profile and group lookups for the retained front

W21.103 targets only the two long expressions of
Uniform2752InteriorBandSieveColGroups in 3ebc95883. It is
separate from W17.SSC on short sets, CS on column trees
and BP on bin rows. In SSC keep the new profile at 3100
in its separate wrapper. The original profOf does not
provide that value. Keep the shared profile reader at
the predecessor selected by SSC.

## Fields

Use 64 items per page. A profile (k,b,e,[v,w,x,y,z])
has v = 16b on all 3100 entries. Store k−2,b,e,w,x,y,z
in 2,6,2,11,12,12,12 bits respectively, low field first.
All fit and k ≥ 2. The decoder reads the 57-bit word,
increments the first field by two and inserts 16b before w.

For the 15582 groups at index i, the first component is
the number of thresholds in [3100,11815,15124,15555]
at most i. The first 3100 lists equal [i]. For the rest,
start fresh pages at 3100. Each page has 65 consecutive
12-bit boundary fields starting at zero. Store cumulative
length after each list, leaving unused final fields zero.
Append the profile indices in their given order, also in
12-bit fields. Read two adjacent boundaries and take their
half-open range in the appended stream. The length of an
individual list is at most 137. Every page endpoint is
less than 4096. The original page divisions for profC and
grpC need not coincide with the storage pages.

Each page receives a low 12-bit tag, 1 through 49 for
profiles and 50 through 245 for groups. Shift it off before
reading any fields. Tags distinguish the low bits of the
literals without any role in the logical data.

~~~lean
def read12 (z i : Nat) : Nat := (z >>> (12*i)) % 4096

def groupIds (z i : Nat) : List Nat :=
  let a := read12 z i
  let b := read12 z (i+1)
  (List.range (b-a)).map fun j => read12 z (65+a+j)

theorem read12_insert (lo x hi i : Nat)
    (hl : lo < 2^(12*i)) (hx : x < 4096) :
    read12 (lo + 2^(12*i)*(x + 4096*hi)) i = x

theorem groupIds_eq (z i a n : Nat) (v : Nat → Nat)
    (h₀ : read12 z i = a) (h₁ : read12 z (i+1) = a+n)
    (hv : ∀ j < n, read12 z (65+a+j) = v j) :
    groupIds z i = (List.range n).map v
~~~

The first follows by dividing by 2^(12i) using the strict
remainder bound and then reducing modulo 4096. Splitting
a packed base-4096 sum at position i gives the required
lo bound by summing the geometric series with digit bound
4095. Use the same proof with denominator 2^57 and then
the seven constituent field widths for profiles. For the
second statement substitute the endpoints and cancel a.
Apply list map congruence on range n with hv. This recovers
entries and order, including the empty case.

## Preserve behavior beyond the last index

The original balanced conditionals select leaf min n (N−1)
for N pages. Induct over an interval of leaves with split
at its middle threshold. In the left branch n is strictly
below the split, in the right branch n is at least the
split. At the root n is nonnegative, so descent gives the
stated saturation. For the public element lookup at index i
first set

    j = 64 · min (i / 64) (N−1) + i % 64.

Use N = 49 or 244 for the original profile or group table.
At j beyond the respective cardinality return the original
getD default (0,0,0,[]) or (0,[]). Otherwise read the direct
entry at j. For example profOf 3136 selects position zero
of page 48, not the default. Simply rejecting i ≥ 3100
would change that result. For callers of profC or grpC
return the original clamped page by enumerating its valid
entries. Keep direct lookups in the element readers.
Keep every existing membership, group length, histogram
and rate check. The new definitions must pass them on
their own, without postulating equality to external data.

## Round trip and price

Run python3 -I -B docs/reduction/scripts/ReaderGroupPages2752.py.
It reconstructs both original threshold expressions exactly,
then checks every decoded entry. The tagged expression
hashes are

~~~
9785825fcda4913b5376e3bf4573bf844b3c42fac3475bf518f4f1614116f085
4fa4f07305bf225fdb31e9ff25412ff9ec845d237c00ce5b5a127f4f84667b4c
~~~

| Expression | Old B | New B | Saving B |
|---|---:|---:|---:|
| profC | 132183 | 45419 | 86764 |
| grpC | 541909 | 253940 | 287969 |

The new sizes include tree dispatch. Allow 34733 B for
field decoding, bounds, page wrappers and transport. Net
−340000 B from the surviving 674911 B layout file in
SupportCuts2752. Do not also count elimination of this root.

For a cost sensitivity start at each original K key with
no deleted ages. Enumerate all subsets of interior arcs
of age at least three and look up the remaining path and
sorted deleted ages in the same column. This yields 352211
requests over exactly 84457 keys and all 15582 groups.
One full group expansion per request visits 5493745 entries.
One per distinct key adds 233321. Allow 42806 short-set
reads and twenty more traversals of all 73287 group entries.
At 20 μs per profile the total of 7235612 visits costs
144.71224 CPU seconds. Allow another 15.28776 seconds,
net +160 combined CPU seconds and zero μG. This prices
one kernel pass with repeated consumers. At a 30% replay
share assign 112 s to elaboration and 48 s to replay if
applying the common split. No measured timing or kernel
validation. Pilot a long group and an entire Pieces client.
