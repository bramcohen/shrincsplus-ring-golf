# One paired run for all Product loads

W21.84 extends ReaderTen2752 at 3e892d9cb. In the width-16
pass put loads 12 through 25 first, then 9,10,11,26,27.
In the width-32 pass use the first fourteen loads in the same
order. Keep the two block-four offer calculations separate.
Use the same support, ceiling, mask and group checks.

## Low projection and a bound on shifts

Apply batch_low from W21.83 with n=14. The specification of
the projected stage-four pair for a hit (d,p) is

    (d mod 2^(284·14), p mod 2^(9088·14)).

Here p already includes the common 13-digit right shift.
Only digits 0 through 50 of each 64-digit panel slot are
queried, so this projection is exact by the local index
argument of W21.83. Retain all cache key checks. At n=19
the convolution has at most 174518 bits even at full
padding. Avoid generating a single very large shift amount.
One option is the following statement for a left shift,
with a parallel right-shift statement.

~~~lean
def shiftChunk (f : ℕ → ℕ → ℕ) (z n : ℕ) : ℕ → ℕ
  | 0 => f z (n % 32768)
  | t+1 => f (shiftChunk f z n t) 32768

theorem chunk_left (z n : ℕ) :
    shiftChunk (fun a b => a <<< b) z n (n / 32768) = z * 2^n

theorem chunk_right (z n : ℕ) :
    shiftChunk (fun a b => a >>> b) z n (n / 32768) = z / 2^n
~~~

Induct on the final argument t with n fixed. The exponent at
t is n % 32768 + 32768·t. For each successor use pow_add
and associativity of multiplication or successive division.
The base is the corresponding natural shift identity. At
t=n/32768 the exponent equals n by the division algorithm.
Even constructing the largest mask needs at most six shifts.
This does not bound temporary storage. Incremental packing by
one slot at a time avoids larger shifts in the constructor.

## Replay

From the two programs of ReaderTen2752 use

~~~sh
python3 -I -B docs/reduction/scripts/ReaderNineteen2752.py run < "$scratch/ten.py" > "$scratch/nineteen.py"
python3 -I -B "$scratch/nineteen.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderNineteen2752.py cuts < "$scratch/tencuts.py" > "$scratch/nineteencuts.py"
python3 -I -B "$scratch/nineteencuts.py"
~~~

SHA-256 of nineteen.py, the full report with LF,
nineteencuts.py and the count records respectively

~~~
c4895e62a14fd65ba20f88a89afce24169d474fd92ef2d370c6086e471920708
eabcdc421a33f99946e9837cac998bd1e4a503ba7dfb446790129115e95bc615
6b10651332d2e71716ae16dff6a105cfcb974a6900fc98023842c9f6883a5173
c62eb040d0cb6912a0293bb755f90d4521617ddaacd871cc26f662941f89f389
~~~

All 33 targets and rows agree. Totals over 84 rows remain
28079.496725589, 9623.986783155 and 7034.283003746 μG.
Stage four now needs 1671 cache hits on fourteen paired
slots each. Contractions drop from 42870 to 21435 and
edge visits from 528508 to 264254. The sum of batch lengths
over the visits stays 4737176. The largest observed
convolution result had 174493 bits.

## Smaller cuts and incremental price

At cap 64 there are 346 contract slices and 1816 quartets
over all streams. Instead use cap 22 for contracts. This
bounds the number of packed result slots in a contract
slice by 22·19=418 compared with 64·7=448 in W21.82.
It gives no peak memory bound on retained kernel data.
Replacing contract=64 by contract=22 in nineteencuts.py
gives script digest
d4e82858cdc99d5a8a96ab87cba59c3e6a2f62e5169b707ec58f66cde6ddeb63.
The new cut count is 978 for contracts and 6774 overall.
At 1973 quartets the increase over W21.83 is 66·112=7392 B.
Reserve 10608 B for extra projections and adapters, net
+18000 B. No credit from the cap-64 variant.

Use the fixed half of the PC visit cost as before. The
incremental estimate is 5372.37·264254/(2·822160) =
863.378334 CPU seconds saved before overhead. Reserve
263.378334 s for shorter cuts and nonlinear costs, giving
−600 CPU seconds sensitivity over W21.83 at zero μG.
Do not use this credit unless the per-slot cost remains
close to constant. No reduction in the number of process
launches is assumed. Pilot the shorter cuts, shifts and
resident memory with actual kernel replay before adoption.
