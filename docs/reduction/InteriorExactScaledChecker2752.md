# An exact integer check for the joint interior budget

The current physical certificate already proves the needed inequality
before rounded replay. `Uniform2752InteriorBandProgram.Program.Checked.exact_bound`
gives `g.amount p.blocks.length ≤ p.exactValue` where `p.exactValue`
is the rational recurrence. The existing `value_bound` adds the
`RecurTarget` and rounded-value equality only after applying this
lemma. An alternate checker can take the earlier bound and certify
the same tight joint endpoint `totalCost exactRows ≤ 4271/2`.

## The physical comparison ends at the rational recurrence

Use the following form of the existing `scaled_bound` proof.
Suppose r > 0, the program a has the existing mark function and
`FullPayment` proof, the block length is 11, and
`scaled a i r` is checked on p with its two continuation functions.
Then

```text
avg_a avg_ticket (F.toPaths.sched selected c)
  ≤ r * p.exactValue / ((16 * 2^k)^q * 2^200).
```

Keep `fiber_bound` with the same trace map and the same fee divided
by r. In its local payment hypothesis use `charge_scaled` to take
the factor r out at exactly one date. Compose the resulting sum of
scaled fees with `Checked.exact_bound` and rewrite the block length
to 11. Rewrite the original fees with `PathsAt.average` and clear
the two positive factors r and the displayed normalization. These
are the existing steps of `scaled_bound` with `exact_bound` at
the one changed line.

For a live selected case, keep the actual menu, the physical
`EntryFit` and `MixFit`, the `Ends` and `PhysicalDate` premises,
the actual token slices, and the first-date index c.2.2 / 4.
As in `SourceCheck.bound`, these supply `FullPayment` and the
checked program. The exact comparison requires neither
`RecurTarget` nor an equality with `roundedValue`. The
`caseBound` comparison therefore gives an upper bound for the
average case mass with r = 257/256. Dead cases have average mass
zero and can contribute zero by the existing `livePair` argument.

## A common positive denominator at each stage

For a fixed physical input p with positive `den` and `front`, use
one positive natural scale S for the entire current pair of flag and
change families in `ratValue`. Represent every rational entry as
its natural numerator divided by S. Set S = 1 initially and use
the exact natural terminal vectors T0 and T4, with an empty change
family. Carry both marked and ordinary components through the
recurrence.

The unscaled integer update follows `qadvRow`, `qadvance`,
`qmixRow`, and the list structure of `qblockStep` with natural
arithmetic. Lookups and fallbacks use the original flag and change
keys, ordering, and default zeros. In `qadvRow`, a maximum of
two entries at the same scale equals the maximum of their
numerators divided by S because S is positive. The result is again
an integer numerator over S after sums and natural coefficient
products. This applies to both components and their common new
term. Local extra and carried extra rows are still at scale S
when combined with the plain row.

At a non-first block, all outputs are divided by `den`.
Keep the computed numerators and set S' = S * den for both
families. At a first block, the mixing weights are natural.
Form the mixed numerator using the same change list, default
weight, and output indices as `qmixRow`. The output flag
family is at S' = S * den * front and the output change
family is empty. List insertion through `qaddChange` preserves
the representation because it only changes keys and appends
vectors. Induction on the block fold now proves that the integer
state divided by its current S equals the full rational state.

The final initial-vector dot product forms a natural N with
`p.exactValue = (N : ℚ) / S`. If a block is supplied with an
upper numerator state instead of the exact one, monotonicity
holds componentwise by the same proof because every transition
coefficient is nonnegative and each maximum is taken before
summing. Prove the list layout and common scale first. Combining
two differently priced states before the maximum can lose the
case distinction that the physical comparison uses.

## The exact weighted ledger

For each live case in pair (k,q), let its numerator and scale
be N(k,q,c) and S(k,q,c). The paid bound asserted by the new
ledger is

```text
sum_(k,q,c) W(k,q) * (257/256) * N(k,q,c) /
              (S(k,q,c) * (16*2^k)^q * 2^200)
  ≤ 2,235,481,520 .
```

The sum takes the 75 priced pairs and their live selected cases.
It keeps the original `caseCover` comparison and the original
pair weight `W`. Define the pair cap to be the sum of the displayed
terms over that pair's cases. The physical comparison and the
nonnegativity of W give the case side of `joint_of_rows` at this
cap. The unchanged spill ticks sum to 3,752,528, so the full sum is
at most 2,239,234,048 = 4271 * 2^19. Divide the result by 2^20
to obtain the tight joint cap. If the outer allocation uses
only the current L.3.ASM bound, the corresponding case allowance
is 2,526,828,315. Spend the tight margin only after the tight
aggregate check has passed.

The final check can group sums with equal denominators or use
block caps with explicit upward rounding and charge those caps in
the same total. Neither option changes the individual transition
checks. The normalized rational values need not be constructed
as Lean fractions inside kernel code.

## Scope and pilot

A small-load and a high-load probe should preserve the same
physical rows and compare the new ledger with the same end
bounds. Count distinct transition rows, largest scale and numerator
bit lengths, paid case terms, and the exact number of old provider
modules that leave the closure. The corrected independent import
cuts expose 1,582,518 R4 bytes for Joint and 612,610 for the sieve
provider. The new physical construction may still import some of
these. The paper establishes the representation and assembly
conditional on the physical inputs and the aggregate inequality.
[Corrected import cuts](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296032075)
