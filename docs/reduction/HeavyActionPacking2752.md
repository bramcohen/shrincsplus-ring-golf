# H3 action packing with one binomial multiplication

This extends [the run calculation](HeavyGateEstimate2752.md) without changing the scalar recurrence or cut. It targets the ordinary and closing loops and the regular part of the phase-two packet loop. It needs no per-edge literals. The finite workload below is for the same penultimate-column experiment.

## Block identity

Fix one source after reset and one subset of surviving marked lanes. Let A be the anonymous count, h the number of surviving marked lanes and k the original center count. For a=0,…,A put i=h+a. The scalar action loop for a fixed mode, test and activation emits

    ceil(m × rate × factor × choose(A,a) / 2^d).

Here m is the source mass or the pooled fee for that test. In a closing pool all marks have already been priced and A=k. Each action has constant d, rate and factor throughout its allowed range. For the unmarked idle action, split Old from Skip when i=k changes the test, since their m values can differ. A pair requires i=k. Include an action with an empty allowed range by a zero mask. A final step has no anonymous thinning and can be evaluated directly.

Let D be the largest d among the blocks being combined. For action b form c_b = m_b × rate_b × factor_b × 2^(D−d_b). Set L=A+1. Choose a power-of-two radix B strictly above max(c_b) × 2^A + 2^D, including any values later masked out. The product

    (Σ_b c_b B^(bL)) × (Σ_{a=0}^A choose(A,a) B^a)

has digit bL+a exactly c_b choose(A,a). Indeed the exponents are disjoint by Euclidean division by L and the product at each exponent is below B. The binomial operand can also be computed as (1+B)^A. The bound on B suffices for the common upward rounding bias 2^D−1. Apply the shift-and-mask argument of HeavyGateEstimate simultaneously to all blocks. Intersect the extraction mask with the allowed interval in each block. An invalid action cannot affect a valid one.

At phase two use A=k for the skip and join columns of the packet. Use the same for the old column only at destination center above three, where it equals skip. At smaller centers compute that column separately from its stored split-dependent numerator, without a second binomial factor. Include leave by copying the join price. Do not identify these columns before the existing per-component rounding. These exceptions do not change the original cutoff or the subsequent pooled price.

## Destination addition

The destination center along a fixed block is i plus zero, one or two. Post-move count, pending, group and flags do not vary with a. The marked update is fixed because the retained subset is fixed. In particular the Old test at full survival has already been separated. Thus removing the center coordinate leaves one destination key per block. Extract the block, shift it by the first center offset in radix digits and add to the packed vector for that key.

One can use the same output radix for every source of a layer. It is enough to take a width exceeding the bit length of a bound on the sum of all rounded components. If a source product needs a wider radix, use that larger width throughout the layer. Alternatively certify after a vector addition that no digit carries using a spare high bit in each digit. For the latter invariant both input digits must be below half the radix. Each sum is strictly below the radix, so the high-bit test on their sum is reliable. When the test fails, split the accumulation or widen before the next addition. Do not discard the high bits.

Induction over the source list shows that each accumulated coefficient equals the corresponding scalar destination sum. Extraction before the next cutoff therefore reproduces the exact drop mass, including the weight five on pending states. This proof needs the individual upward roundings. Moving the ceiling after destination addition could change the next cutoff comparison.

## Work count and decision test

In a fresh replay count one source at the entrance to the thinning loop, after any pooling, and one block product opportunity for every retained marked subset actually visited there. Count one coordinate per admissible anonymous survivor count before iterating over modes and actions. Final dates use one retained subset and one coordinate. The integer replay produced the same 114960882 ticks.

| t modulo 4 | Sources | Product opportunities | Coordinates | Original emissions |
|---|---:|---:|---:|---:|
| 0 | 4063335 | 4063335 | 11489274 | 109534645 |
| 1 | 8362539 | 14445247 | 34440945 | 281184684 |
| 2 | 4380530 | 4380530 | 13771711 | 147266457 |
| 3 | 5327127 | 5327127 | 18885852 | 203618067 |
| All | 22133531 | 28216239 | 78587782 | 741603853 |

With 2000 seconds per pass the whole calculation must average at most 70.88 microseconds per product opportunity, including formation of action scalars, destination addition, packet exceptions, table lookups, terminal pricing and all other overhead. This is a throughput target. The replay counted scalar operations and did not benchmark the packed implementation. An individual packed multiplication can be much more expensive than a scalar transition. There are still about 400 million contiguous output runs before combining equal destinations. A first benchmark should isolate phase one on the layer (16,29,37,33), with scalar and packed results compared digit by digit. Report formation, multiplication, rounding and destination costs separately. Abandon this variant as a complete solution if its full per-opportunity cost alone exhausts the target.
