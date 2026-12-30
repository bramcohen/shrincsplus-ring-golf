# Reading the selected pointers for every owner

The owner index supplied by the digest only chooses which path to
open. At a successful callback both root pointers are present. Descend
from these very same registers separately for every owner R. This
uses no new hash queries.

For K = profile x.p, write T = OwnerPath.top (PathWire.owner K),
N = 2^(T+1), and assume R < N. Set J(m) = ownerIndex K R m.
At level m ≤ T prove that the ordered pointers observed at m are
occupied at positions 2 J(m+1) and 2 J(m+1)+1. At T, J(T+1) = 1
by the strict bound on R and the two root registers are occupied
by OwnerView.first and second. Given the pair at m, the chosen
pointer is occupied at J(m) by ownerStep and ownerBit. If m > 0,
ownerRange puts J(m) strictly below N and at least two. Hence
At.pair and observed_next supply the next lower ordered pair.
Induct down to zero. There J(0) = N+R. Use Origins.tipRead with
the actual layout, not an arbitrary pair with matching payloads.

With the concrete pointer defined by

```lean
def ownerHalf (p : Place) (s : MachineState) (R : ℕ) (i : Fin 2) :=
  let ptr := OwnerPath.chosen R 0 (PathWire.observed (PathWire.profile p) R s)
  let pair := Lower.children s ptr
  if i.val = 0 then pair.1 else pair.2
```

the target is

```lean
theorem OwnerView.halfPointer (view : OwnerView x A c L s)
    (size : (height x.p).count = h.count) (o : Fin h.count) (i : Fin 2) :
    ∃ k : Fin 25, halfSlot o i k ∈ L ∧
      ownerHalf x.p s o.val i = addrOf (halfSlot o i k)
```

The two children in TipRead are the cached pointers at 0 and 1.
The owner word is exactly R since the field reads N+R−N and
R < N ≤ 64. RootQuery.live gives the two retained half cells.
For a realized snapshot, its size equality and snapshotSize supply
the count hypothesis, and the position equality substitutes x.p.

For a half sector t, read the half pointer at side t. A matching
rank i must satisfy Snapshot.linked for that pointer. For a quarter
sector, take side (t−2)/2 and child (t−2)%2. A matching rank has
a retained quarter slot whose address equals the corresponding
child pointer of the selected half. Choose a matching rank when
there is one and return none otherwise. Thus every returned choice
is present and uses the correct physical links. If a selected pair
of quarter nonces is represented by a legal half rank, that rank
witnesses the half test and its two child ranks witness the quarter
tests by Width.fits. The remaining table obligation is to show this
representability for the three profile widths. A bound of 25 alone
does not imply the 17 or 15 bound of a narrower profile.
