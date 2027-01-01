# A depth-ten representation of all guard fee lookups

W21.101 uses W21.80's fee identities in the stored bank
itself. This differs from simplifying the arrival sum at
each state. Apply after W21.89–91 on q = 9 through 27.
In Product.CellCommon at 6263f64d0 use the following local
definitions and target statements.

~~~lean
def shortFee (q j : ℕ) : ℕ :=
  if j < 5 then computeGuardFee q 0 j 0
  else if j < 740 then guardFeeLeaf q (j + 240)
  else if j < 985 then
    computeGuardFee q (4 + (j-740)/49) 0 ((j-740)%49)
  else 0

def shortAddr (i : ℕ) : ℕ :=
  let k := i / 49 / 5
  if k = 0 then i / 49 % 5
  else if k < 4 then i - 240
  else if k < 9 then 740 + (k-4)*49 + i%49
  else 985

def shortBank (q : ℕ) : NatBank :=
  NatBank.build (shortFee q) 10 0 1

def inflateFees (b : NatBank) : NatBank :=
  NatBank.build (fun i => b.get (shortAddr i)) 12 0 1

theorem shortAddr_lt (i : ℕ) : shortAddr i < 1024

theorem shortFee_eq (q i : ℕ) (hq : 9 ≤ q) :
    shortFee q (shortAddr i) = guardFeeLeaf q i

theorem inflateFees_eq (q : ℕ) (hq : 9 ≤ q)
    {b : NatBank} (hb : b = shortBank q) :
    inflateFees b = buildGuardFeeBank q

theorem inflateFees_get (b : NatBank) (i : ℕ) (hi : i < 4096) :
    (inflateFees b).get i = b.get (shortAddr i)
~~~

## Proof

Write i = 245k + 49t + r with k = i / 49 / 5,
t = i / 49 % 5 and r = i % 49. Euclidean division yields
t < 5 and r < 49. The cutoff in guardFeeLeaf is 2205.
All the following address bounds use only these divisions
and multiplication by constants.

* k = 0 maps to t < 5. In computeGuardFee the first branch
  applies for every r, so substituting zero gives equality.
* 1 ≤ k < 4 gives 245 ≤ i < 980. Subtract 240 to obtain
  5 ≤ j < 740. Adding it back reproduces i.
* 4 ≤ k < 9 gives 740 ≤ j < 985. Dividing j−740 by 49
  recovers k−4 and the remainder r. Both guardMean and
  guardHist take their defaults independently of t. Thus
  computeGuardFee is unchanged when t is replaced by zero,
  including the r = 0 branch.
* k ≥ 9 gives i ≥ 2205. The full leaf vanishes, as does
  the sentinel at address 985.

These cases prove both shortAddr_lt and shortFee_eq on
all naturals. In particular no assumption about valid state
ranks or fee lanes is needed for the builder equality.
By the NatBank analogue of PairBank.build_get, reading
a depth-d builder at i < 2^d returns f (base + i*stride).
Induct on depth. At zero the bound forces i = 0. At a
successor, apply induction with quotient i/2, twice the
stride and base increased by (i%2)*stride. Division with
remainder gives the stated index. For inflateFees_eq,
substitute hb and use this lemma at depth ten and shortAddr i.
Then shortFee_eq gives equality of the two leaf functions
by extensionality. Applying the depth-twelve builder to both
functions gives exactly the desired equality. Applying the
same read lemma at depth twelve proves inflateFees_get.

The index bound on the last statement matters. For example
at i = 4096 a depth-twelve tree takes the same path as
at zero, while shortAddr 4096 = 985. A bank with value one
at zero and zero at 985 distinguishes the two sides.
Use i % 4096 for a total lookup variant, or use the full
builder equality directly.

## Integration

Materialize the two halves of shortBank at depth nine,
bases 0 and 1 and stride 2. Use the W21.90 four binary
refinements per half, yielding 32 kernel checks of depth
five per load. This keeps the same number of checks and
avoids larger declarations. W21.91 can substitute the fast
fee function inside the short builder via fastGuardFee_eq.
Keep the inflated term as the logical gBankQ definition.
Apply inflateFees_eq at the former assembly site. The PC
evaluator reads the compact term directly via inflateFees_get
at valid indices. Keep the old logical Receipt and guardOf
even for callers at arbitrary indices. Do not materialize
the inflated value with a second eval%.

## Verification and price

Run python3 -I -B docs/reduction/scripts/ReaderSmallGuard2752.py
with ProductTimes.tsv. Every one of the 4096 positions for
each of 19 loads matches the original table. Exactly positions
0 through 985 are addressed, with 985 the zero sentinel.
The stored leaves decrease from 77824 to 19456.
The comparison digest is
ef8ca3bf6f0f05885397aba8eeb1e44dba8d747e16ef9d4ce8163eba081f2f86.

There are 17 timed Defs files with 174.96 CPU seconds gross
and 17.78 clipped. Add 86.87 clipped for A/B and withhold
36.00 gross relief already assigned to W21.91, leaving
68.65. If half scales with active positions, reducing 2205
to 985 yields 18.99 seconds before dispatch and proof cost.
Reserve 8.99 for that overhead. Net sensitivity +10000 B
and −10 CPU seconds, zero μG. No charge reduction for the
zero padding or smaller proof leaves. Inspect actual kernel
retention and the cost of unfolding inflateFees before
taking this trade.
