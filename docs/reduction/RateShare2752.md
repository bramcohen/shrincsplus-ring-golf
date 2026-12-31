# Retained rates with two previous headers and eleven front slots

The RetainedArithmetic source at a72f311e5781555a1a3be640f6c89888ef103ed7
is byte-identical to the purchased version at dd3892580. Keep dated
inputs, the 28-bit block bank and all fee arithmetic fixed. The intended
Lean interfaces inside Retained.Recorded are

```lean
private def readHeaders (data : Nat) : Nat
private def readFront (data : Nat) : Nat
private def rateAt (entries : List (Nat × Nat × Nat)) (fronts : List Nat)
    (j : Nat) (b : Bool) : Raw
def rates (e : ℕ) : ℕ → Bool → Raw
```

For 612 successive headers, use the header two positions back as a
predictor, zero before the beginning. A header contains one 16-bit
guard and nine 10-bit labels. Emit a zero bit for a matching field
and otherwise a one bit followed by the field itself at full width.
Before row i keep the last two reconstructed words, the unread suffix
and the sum of reconstructed words shifted by 106 times their index.
The bit test restores the next field by equality or literal projection.
Their offsets 0 and 16+10z for z from zero to eight partition 106 bits,
so addition creates exactly the new header. Shift the registers by one
and append the word. This inductive invariant also holds when crossing
an endpoint boundary because the predictor is never reset. The payload
has 31820 bits including any high zeros.

Each of 59 front numerals has seven 225-bit lanes. In low-bit-first
order a zero bit denotes a zero lane. A one followed by zero carries
33 high bits and has 192 low zeros. A one followed by one carries all
225 bits. Require exact divisibility by 2^192 for the short nonzero
case. Decoding seven consecutive tags restores the full numeral by
the same disjoint-field argument. All 413 lanes cost 55369 bits before
individual hexadecimal rounding. Materialize the resulting numerals
using eval% so the existing kernel checks see ordinary constants.

For each endpoint, list its eleven distinct front references in order
of first appearance. For row i below four select i/2. From four through
seven select i−2. From eight through 27 select six at even indices,
and at odd indices select five below 15, seven below 23 and eight
otherwise. From 28 onwards select 9+i%2. Compare these references with
every old position before changing the source. The original date clamp
u = min j 35 and index i = u below four, 2u−4+b.toNat otherwise, always
select one of the 68 compared positions. Retain the endpoint dispatch
including its default. Thus every argument, including a date past 35,
gets the same four Raw fields. No new premise is used by the downstream
validity and quote checks.

Run `python3 -I -B docs/reduction/scripts/RateShare2752.py` from the
repository root. The reconstructed module is 51517 bytes with SHA256
`3be1b36eeee475b74c39019d9b7d7b240b292e55fd2ee7461a3a4c6b2a88d06c`.
The script preserves the reader definitions in the source and rebuilds
the literals and endpoint references from the pinned parent.
