# Schedule interface for pooled Interior ticks

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.PS | 2 | astra-w17 | Declaration audit at a2f2e5a3b | 0 | 0 | 0 |

The first missing payment is for a single nonempty fibre. In the
namespace and opens of Uniform2752InteriorScaled at a2f2e5a3b the
following is the proposed statement to supply its paid premise.
The source is fixed across the entire pair, including the menu rate.

```lean
theorem paid_of_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (g : ℕ × ℕ) (cost : ℕ)
    (bill :
      (∑ c ∈ (cases selected k q).filter (fun c => bandKey k q c = g),
        ∑ x ∈ S.family.toPaths.members selected c,
          avg (fun a => avg (S.family.toPaths.mass x a))) ≤
        handoff * ((cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))) :
    (∑ c ∈ (cases selected k q).filter (fun c => bandKey k q c = g),
      avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
      handoff * ((cost : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))
```

Rewrite each summand with PathsAt.average. No new inequality is
needed for this step. The actual obligation is bill, specialized to
S = fromTickets k q lo hi (menuAt q rate), g in the image of bandKey,
and cost equal to the cost of that group. If path prices are easier
to produce, replace each member average by its upper bound under
the two sums. No allocation of a pooled payment to individual cases
is required. The weighted cap for the sum of the costs and tickSum cs
remain separate inputs of grouped_tickets.

## What blocks retirement

* In InteriorBandSchedule only joint_of_paths consumes the old tick
  theorem and numerator. Keep PathsAt through compare. In BandAssembly
  separate Certified, Sound.hX and joint_of_kernel from Kernel, Schedule,
  previous, kernelCost, Sound and sound_of_paths. Retain the selected
  plan and the schedule partition. JointSchedule.toPaths uses PathsAt
  and its comments refer to joint_of_paths. The references to 2530580843
  in BandRoute, LowBalance2752, SecurityBands2752 and SecurityInputsBands
  take a numeric inequality. The scaled conclusion implies it since
  4271 times 2^19 is 2239234048. This is a declaration inventory only.
* A pooled sum comparison cannot give the old per-case bill. For
  costs (2,0) and allowances (1,1) the sums agree but the first case
  fails. SourceCheck.bound already rounds each case and uses handoff.
  It does not pay a smaller shared prefix bound. The physical proof
  still needs to reach the first block before prefix rounding, then
  apply the prefix checks for all contributions with the same key.
* Neither this statement nor the scaled route supplies actual costs
  or proves bill. The 631 groups in the numerical replay do not fill
  that gap. No file removal, build validation or size credit here.
