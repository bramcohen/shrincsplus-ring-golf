# From the charged row to physical indices

Continue SignLogUpperFront2752 in the same namespace. Label is Fin (2^128).
Use the two record projections separately. For rs : List Rec define
slot rs i = rs.getD i ⟨0,0,0,0,0,0⟩. Let valOf r be value r as a Label.
Each limb is below 2^64, so this conversion is exact. A shown list has
the following specification.

```lean
def shade (m : ℕ) (x : Label) := x.val % 2^120 % m
def color (m : ℕ) (x : Label) := BitVec.ofNat 32 (shade m x)
structure Shows (m : ℕ) (rs : List Rec) (xs : List Label) : Prop where
  values : rs.map valOf = xs
  tags : ∀ i, i < rs.length → (slot rs i).tag = color m (valOf (slot rs i))

def picks (p : ℕ → Bool) (c n : ℕ) := (List.range' c n).filter p
```

Filter the zero-based indices by equality with the drawn tag. Mapping
valOf after slot over these indices gives exactly the stable filter of
xs by equality of color. To see this, map slot over range rs.length,
which returns rs by extensionality at each index. Commute filter with
map and use tags on each index in range. This works for any subsequent
pair constructor. At a root child with b < m ≤ 128 the cast equality
of colors is equivalent to shade = b because both sides are below 2^32.
In particular the length of tagIdx is the size of this filter.

For a step 2j the supplying list shows left.take (j+1). Its last slot
therefore shows left[j]. The partner shows right.take j. Apply the
filter equation then pair each survivor on the right of the drawn
element. This is newp_even_eq for the test of equality of colors.
At step 2j+1 the supply is right.take (j+1) and the partner is
left.take (j+1). Flip the pair constructor and apply newp_odd_eq.
The test is symmetric. The index in the record list is the same as
the index in the corresponding full child, since the list is a prefix.

For a scan from c of length n, let the predicate on offsets be
fun i => p (c+i). If firstHit returns none, picks p c n is empty
by firstHit_none. If it returns some i, split range' c n before the
offset i. The prefix of length i filters to empty by firstHit_some.
The first remaining entry c+i survives, followed by precisely
picks p (c+i+1) (n-(i+1)). When n = end−c and i < n the last length
equals end−(c+i+1). Mapping the pair constructor gives Front.hit.
For an ordinary row curIdx_eq decodes the updated cursor to c+i+1.
For root, tagged_eq maps the same full filter to addresses. Unique
links give rootRest of the new cursor equal to the tail, by
linkAfter_split. Thus no link points to an earlier copy of the hit.

For insertion, a logical record for a pair has valOf equal to labelDec
by pair_value, and its tag is color by reduction modulo 2^120.
Every tip has parent modulus one by the three schedules, including
HT1 at 992..1023. Both the physical remainder and color are zero.
The new record has valOf outside the earlier prefix by Nodup, which
prevents a twin. In a root child use the bucket bound at the prefix
including this record. The filter has grown by one, so its earlier
length was strictly below 256. Updating the prior link changes neither
projection. The two Shows clauses therefore hold after all three
kinds of insertion.
