# Regenerating book rows and ratio fields

## Approach and estimate

Preserve row order, the score checks and every existing witness value.
Store the first quotient and the sequence of remainders in each book
list. For ratios store just the pair of inputs. Estimate about 130 KB
of book savings before packing, allowing a few KB for decoding and
call sites. The ratio table may save another estimated 30 KB.

## Worked argument

At `2a3215ed5da29177fb4c67402fa3bcd2501de380`, the 17 books
for q from 29 through 45 have 44 pairs each. Use zero for the empty
list. For a nonempty list let a be the first code divided by 16,
rounded down. Check a fits in 12 bits and the quotient at index j
is a minus j. Place a in the low 12 bits and each remainder at
bit offset 12 + 4j. Every remainder is nonzero and fits in four
bits, so the bit length above the header rounded up to a multiple
of four determines the list length. The two fields never overlap.
Extracting each remainder and adding 16 times its quotient thus
recovers the code at that index.

For each pair (r,d), evaluate the existing chosenInt at the empty
list for M. At each of the seven singleton weights divide its value
by 2048 to obtain the corresponding one entry. For each k from 1
to d, take the first k entries J of [1,1,2,2]. Divide chosenInt
at J by 2048^k to undo the scaling in mixedInt_eq. Reduce the ratio
of that value to the product of the corresponding singleton entries
by dividing both parts by their gcd. The choice of J is a finite
recipe for these rows. The existing checker must still verify the
inequality over all admissible multisets.

## Measurements

Run `python3 -IB docs/reduction/scripts/size_book_fields_2752.py`
with the pinned revision available in Git. Python recovery checks
24,539 codes in 748 nonempty lists. The ASCII list literals measure
171,901 B before and 33,532 B after encoding, excluding call sites.
The script checks all 166 rows with the original exact rational
implementation, including reduced numerator and denominator separately.
The four prefix lengths occur 166, 166, 113 and 56 times respectively.
Lean integration and packed savings remain gaps.

## Lean replay

Pass `--pilot DIR` to the same script, where DIR is the scratch
src directory for the pinned toolchain. Run `python3 -IB tools/build.py
CheckRatioFields2752 CheckBookFields2752` there from the build root.
The ratio probe extracts the eight computational definitions, spells
out Nat and Int and annotates the Nat binder in remPow for the minimal
import. It compares six fields per entry in order. The book probe
compares the entire list of pairs for each q. Measured separately
with tools/build.py at Lean 4.33.1, both modules passed. These are
reflexivity proofs against the original literals after eval%
elaboration. They do not test the full consumer modules.

Measured in the integration draft by comparing UTF-8 file lengths
against the pin, the books including the unchanged index went from
194,496 to 57,181 B. Uniform2752LargeFirstCheck grew from 856 to
1,191 B. Uniform2752SweepSelectionCert went from 38,490 to 4,678 B.
The net raw saving is 170,792 B. Running tools/build.py --check-imports
on Uniform2752LargeFirstBooks and Uniform2752SweepSelectionCert
reported 3,323 modules, 110 external imports, zero unresolved imports
and zero excluded-table references. Full elaboration is still open.
