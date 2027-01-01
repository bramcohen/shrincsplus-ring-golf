# Regenerating Front profiles with a relaxed suffix bound

Use Uniform2752InteriorBandSieveShortFast and open its namespace,
Uniform2752InteriorBandSieveShortRef and Uniform2752InteriorBandSieveRef.
The previous right endpoint constrains the **actual** search. Drop it
only when calculating a lower bound for the remaining uncovered gap.
The smaller table loses very little pruning and shares entries across
all prefixes ending in the same arc with the same zero flag.

```lean
def lower : Nat → Nat → Bool → Nat
  | 0, l, _ => width - hiOf l
  | d+1, l, z =>
    ((List.range NA).map fun j =>
      if ok l 0 z j then lo j - hiOf l + lower d (j+1) (z || age j == 0)
      else width - hiOf l).foldr min (width - hiOf l)

theorem lower_le (d l p : Nat) (z : Bool) (xs : List Nat)
    (hx : xs ∈ chains d l p z) :
    lower d l z ≤ gapFrom (hiOf l) xs

def generate : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, l, _, _, g => if g + (width - hiOf l) ≤ MAXG then [[]] else []
  | d+1, l, p, z, g => (if g + (width - hiOf l) ≤ MAXG then [[]] else []) ++
      (List.range NA).flatMap fun j =>
        if ok l p z j = true ∧
          g + (lo j - hiOf l) + lower d (j+1) (z || age j == 0) ≤ MAXG then
          (generate d (j+1) (childPrior1 l) (z || age j == 0)
            (g + (lo j - hiOf l))).map (j :: ·)
        else []

theorem generate_eq (d l p : Nat) (z : Bool) (g : Nat) :
    generate d l p z g = walk d l p z g
theorem paths_eq : generate MAXM 0 0 false 0 = shortSets
```

For any List Nat its foldr min v is at most v and at most each
member, by induction using min_le_left and min_le_right. For
lower_le induct on d generalizing the state and xs. The empty chain
uses the stop option. For a nonempty chain invert mem_flatMap and
mem_map in chains. The true guard ok l p z j implies ok l 0 z j
by monotonicity of max in the second argument. Select this arc in
the minimum and use the induction hypothesis on its actual child,
rewriting hiOf_succ. No claim is needed that the cheaper search is
physically feasible.

For generate_eq induct on d generalizing the other inputs. Compare
the flatMap branches at each j. When both tests pass apply congrArg
to the induction hypothesis. When the new guard fails and the old
one passes, the old child walk is empty. Otherwise walk_eq and
mem_filter supply xs with spent + gapFrom ≤ MAXG, contradicting
lower_le and the failed guard. The reverse discrepancy is impossible
by nonnegativity. Apply shortFast_eq at the root. This is list equality
including order and multiplicity. Rewrite shortSets in entries and
leave the exception test, deleteRef, profile, colOf and feeOf alone.
The resulting entriesAt and all extraRef are unchanged, at 0 μG.
A memoized lower table needs a separate refinement or checked lookup.

## Search sizes and profile replay

[FrontReach2752.py](scripts/FrontReach2752.py) counts root and admitted
children. The accumulated-gap test alone visits 235,324 nodes. The
relaxed suffix bound visits 61,424 and the full bound 61,307.
The two suffix caches contain 437 and 7,338 states respectively.
All three counts give 42,806 accepted paths. Comparing the relaxed
stream to the full search path by path reproduces every gap. Removing
the three exceptional covers leaves 42,803 profiles and 352,211
deletion records. SHA-256 of the profile stream is
`c27ede2c9a8bd5744b5cd0a0ca5b5346eebd8084bbdd8fb4b704f98240faf463`.
Each LF-terminated line contains the path length, arc indices, gap,
number of missing endpoints, five image sizes, column and fee in
decimal with single spaces. SHA-256 of six summary lines is
`215fc27262104892a1deded0fcb7ab5f219df8721b3720d6f62e72ceeee70e10`.
