# Front sieve without a literal column tree

Use InteriorBandSieveGroup and InteriorBandSieveExtraGroup at
cee444f0a. The 352,211 deletion records for nonexceptional short
sets represent 84,457 keys and 233,321 distinct key-profile pairs.
The maximum over completions matters. Summing independently over
every record at q = 29, r = 42 raises the first-class-zero,
near-index-two sieve entry to over twice its original value in the
reference calculation. Keep the full key and the coordinatewise
maximum. Replace the literal grouped trees by the following fold.

## Lean target

In a fresh namespace open Uniform2752InteriorBandSieveGroup,
Uniform2752InteriorBandSieveExtraGroup, Uniform2752InteriorBandSieveShortRef
and Uniform2752InteriorBandSieveUpperRef. Let α have lawful Boolean equality.

```lean
variable {α β : Type} [BEq α] [LawfulBEq α]

def bucketSum (E : List (α × β)) (G : α → List β → Nat) : Nat :=
  ((keysOf E).map fun k => G k ((E.filter fun e => e.1 == k).map Prod.snd)).sum

def splitSum (p : Nat → α → Bool) (G : α → List β → Nat) :
    Nat → List (α × β) → Nat
  | 0, E => bucketSum E G
  | _+1, [] => 0
  | n+1, e :: es =>
      splitSum p G n ((e :: es).filter fun x => p n x.1) +
      splitSum p G n ((e :: es).filter fun x => !(p n x.1))

theorem splitSum_eq (p : Nat → α → Bool) (G : α → List β → Nat)
    (n : Nat) (E : List (α × β)) : splitSum p G n E = bucketSum E G

theorem extra_buckets (p : Nat → BinKey → Bool) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      splitSum p (G q r caps i h) n (entriesAt col)
```

For any predicate b on keys, the keysOf of the filtered records and
the filtered keysOf of the records are nodup lists with the same
members. Unfold keysOf and use mem_dedup and membership of a map and
a filter. For each retained k, filtering the retained records for k
is exactly filtering all records for k. Prove by list induction or
filter_filter followed by cases on key equality. Apply sum_nodup_eq
and map congruence. Hence the two child sums add to the original
sum by partitioning the original keys. Induction on n proves splitSum_eq
for all predicates, even constant ones, with no collision assumption.
For extra_buckets use extra_split and splitSum_eq. For each key,
itemsOf is dedup of the list in bucketSum. Apply G_congr with
mem_dedup. This last step is important for long runs of identical
profiles. No quadratic profile deduplication is necessary.

## Pilot size and limits

Take the remainder and sorted age list from the key. Fold over their
concatenation separated by 69, starting at zero and updating
x to 71x+d+1. Use bits 13 down to 0 of this number. Across the
columns the 58,695 nonempty leaves have at most seven distinct
keys apiece. The sum over leaves of record count times distinct
key count is 672,679. The largest leaf contains 1,116 records.
Evaluate each leaf once, caching its raw rows for all loads. Only
the routing decisions may omit fields. Equality inside the leaf
must compare all five fields.

The replacement is exact, 0 μG. It targets ColData and ColGroups,
overlapping W20.FP4 and W21.103. No byte or time credit until tested.
Generating entriesAt itself from short paths and efficient simultaneous
evaluation of G at multiple rates are separate tasks. The scalar
theorem specifies each coordinate of a shared array.
