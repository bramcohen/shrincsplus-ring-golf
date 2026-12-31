# Generate the SmallV declarations once per load

W19.33 is a source-size option for the 28 SmallV modules at
315d20a4c. Retain the terminal t16_11 numeral in each module,
its namespace, options and all five axiom diagnostics. Use one
shared command taking the load to emit the intervening definitions
and proofs. Keep the original names, including the public val,
v, pass0 through pass3 and verified, accessible to subsequent
declarations. Avoid hygienic renaming of those references.
Keep the 28 compilation boundaries and separate proof budgets.

## Declaration order

For b from 10 down to 5 emit only the width 16 entry. For b
from 4 down to 0 emit the widths 16,32,64 in that order. The
argument to deriveWord is the next entry at width 16 if b≥4
and at the current width otherwise. The first use has date
11 and the retained terminal as its input. Inductively each
later input is available from the preceding date in this order.
In particular width 32 or 64 at date 4 takes the width 16
continuation at date 5. Sharing the date 4 value itself would
not follow from this argument.

Emit val by sorting the 22 keys in increasing lexicographic
order and ending with the same wildcard zero. The preceding
induction gives the original values at every key, and the
wildcard gives equality on all other inputs. Use lookup val
for v. Emit exactly the original four checks at the given load
and retain the original Series.split proof. A command elaborator
can submit these as separate ordinary declarations. Require
the original decide +kernel checks to replay.

## Pilot and price

Run scripts/ReaderSmallForms2752.py. With just the 28 original
terminal literals it reproduces the 28 files byte for byte.
Concatenated in increasing load order their SHA256 is
3237e717c4d5485e260da72809f6c1934530d4ea213bf59bb2db47a3c6b3c69d.
Of 96035 B total, 27771 B are terminal literals. Count only
58398 B between the terminal declaration and the diagnostics,
excluding all header and diagnostic savings. Reserve 13398 B
for the shared code, imports, calls, spacing and naming overlap,
leaving 45000 B net. Allow +28 CPU seconds for command expansion
at one second per module, subject to queue measurement. No μG
change. Avoid double counting any other replacement of these
proof bodies. A modified checker from W19.29–32 would require
a revised generator and a fresh byte count.
