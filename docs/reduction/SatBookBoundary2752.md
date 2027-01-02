# Preserving physical Sat invoices with a lighter book interface

This develops the light SatRoots split in
`LatePooledArithmeticBoundary2752.md` without changing
the terminal invoices. The fully pooled replacement in
`LatePoolTerminal2752.md` exceeds the proposed caps at
load 17. Reusing the selected detailed invoice is important
if this route is to preserve the existing arithmetic.

## Structural book and physical comparison

Separate the natural opening
`Packed.beginning` and its rational identity
`beginningEq` from
`Uniform2754ChainPrefixProofBeginning`. The identity is
proved by expanding `starting` and the opening, casting
the finite sum, and dividing by the same positive
scale and binomial denominator. The proof uses `decode`,
`origin`, and `starting`. Its later `compute`
theorem uses a `Receipt`. Retain that theorem with
the legacy receipt imports. The `rootCharge` definition
can stay there too, since the Sat book only needs the
beginning and its identity.

The following declarations in
`Uniform2754ChainPrefixProofPacketBack` can be grouped
without the legacy `compute` theorem.

| Declaration | Required proof ingredients |
| :--- | :--- |
| `runSheet` | `nextSheet`, `boosted`, and the decreasing run index |
| `entry` | `runSheet`, `lift` and `Packed.beginning` |
| `rewindEq` | `Badges.back`, `packetStep`, and agreement at the row's actual load |
| `entryEq` | `rewindEq`, `Badges.book` and unfolding the zero-stage opening |
| `lastSheet`, `terminalEq` | `Ending.page`, `Sheet` and the definitional lifting identity |

The first four are structural. They do not need either
the old `Receipt.valid` path or the terminal-library
conversion. Keep the last two in a separate invoice side
if the alternate terminal supplier describes its sheet
another way. The existing `entryEq` establishes a
particular useful substitution. If decks `D₁,D₂` both
agree at the actual load and width below the entry stage,
then their `entry` amounts are equal. Both are equal
to `Packed.beginning` of the same `Badges.book` at stage
zero with the same sheet and switches. No pointwise deck
equality is needed. If a numerical checker establishes
agreement only at 28, a separate restriction lemma or
the original small-load source deck is still required.

The arithmetic comparison in
`Uniform2754ChainOrderedProofNativeAfter` has another
thin boundary. Move `lowerBill`, `lowerLast`, and
`pricedLower` together. Their proof ingredients are
`NativeJoint` and its native-cost, paid and monotonicity
lemmas. In particular `pricedLower` rewrites
`directTotal`, invokes the physical `nativeCost`
with the pointwise minimum of the two existing bills,
and transports the coarse last value by `lastMono`.
This proof uses neither the sparse `PartialPage`
representation nor the legacy `computeLower` and
`fullAfter` theorems. The chosen invoice definitions
`blend`, `selected`, `selectedBill`, and
`selectedSheet` can then use the thin physical module,
the existing ready and sliced invoice providers, and
the terminal lift. Keep the old sparse/rounding clients
importing the legacy umbrella.

With those boundaries, the current `satCompute` can
use the same `pricedLower` and supply its local
invariants from `Badges.checked` and `Packed.realize`.
The present `satPrice` proof still supplies the
coarse and fine inequalities through `upperPool`,
`upperPage`, `Ending.Invoice.certified`, and the same
ready and selected bills. No terminal pricing premise
or numerical check is replaced. To migrate the provider
the new physical proof must avoid bringing the umbrella
back through any of those four references or the source
deck. A file retaining the umbrella for another theorem
still restores its dependencies.

## Price status

This is a declaration-level dependency proposal. The source
for each separation was read on `ee9516ae9` and the
quantitative import cut remains Cedar's conditional cut on
the older bundle. It exposed up to 1,369,589 raw bytes from
the generic book side when preserving only the light book,
or 334,482 R4 bytes on the earlier SatBill side. Those
figures overlap existing SatDirect restoration accounting.
They do not price the revised physical side above. To
earn bytes, replace both incoming proof consumers on the
same archive and remove any legacy sparse and receipt
imports that no other root uses. The same directories
and cap proofs can then check the same opening statement
with zero numerical change. I did not write Lean or run
a build.
