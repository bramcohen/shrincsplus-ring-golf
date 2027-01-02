# Count constraints inherited by every live edge

Define exitCap k c b as c.2.1 plus extra k b for b < 9, and 33 otherwise.
For Joint.History.Sites.centersAt the limit at time 4*b is before b
for 0 ≤ b ≤ 11. At zero use q ≤ 28. At one identify centersAt with
hits B₂. Otherwise use B₃ indexed by b-2. In either case the negated
spill disjunction excludes a count above the limit. For all blocks
Sites.block_limit also bounds arrivals by 14.

```lean
theorem edgeCounts (S : Source k q) (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported S.family c) b s x) :
    s.2.2.1.val ≤ Dated.before b ∧ x.2.2.1.val ≤ Dated.before (b+1) ∧
    ∃ arr ≤ 14, ∃ out ≤ exitCap k c b, s.2.2.1.val + arr = out + x.2.2.1.val
```

Choose a nonzero member mass. By the definition of Family.mass one
nonzero summand equals the descriptor after fill. That operation preserves
blockExits and blockCenters. The base is measured on the actual bucket
and ticket with Helpers.A. The matching path key bounds the first nine
exits by adjusted_le. For the last two, measured_counts gives out ≤ 12+14
and hence out ≤ 33. Apply trace_vertex at the entering time and read the
successor from trace. This proves the two bounds and the equation using
the actual arrival and exit counts, independently of the menu choice.
In particular the first-date sieve bound n ≤ before b is automatic.
The equation also prunes jumps above n+14 or below n-exitCap.
