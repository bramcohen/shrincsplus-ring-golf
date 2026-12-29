# Live stages of the failure-log signer

Use [SignerLog.sub](../../src/SignLogImage2752.lean) throughout.
The lower response handlers return zero after the fourteenth
refusal. In a two-nonce run on the default public input, fourteen
HT2 refusals at d = 0 returned zero at 0x1c88. The next stops were
0x142c and 0x1450. Nonce one reached d = 1 and passed HT2 on the
first offer. The corresponding original signer halted at 0x1374
before reading nonce one.

The four miss entries are 0x142c, 0x143c, 0x8cd8 and 0x8ce8. The
last two enter the branch and owner log writes before the common
retry. Keep the log invariant with the live history. Select using
`selectPhys` and evaluate the paid visit via `jobPhys` and
`bridgePhys`. An issue denotes a successful halt. A rejection or
timeout still requires a separate exclusion.

The logical stages use the actual 310-step paid decoder and three
tree segments on the failure-log image. Each tree is indexed by its
upper address. Run its zero-leaf representative, record its replies,
take its success flag and cost, then evaluate the selected leaf using
only those replies. On a passing stage inclusion of the selected
trace in the representative trace suffices to recover the target.
The failing stage needs no selected target. Pass that natural number
to the next segment. The owner uses the actual digest and salt.
## Choosing the stage program before the table

The first live template depends on oracle answers written into the top
heap. A fixed machine state outside the table binder would also freeze
the incoming HT2 target. Instead take only the secret key and message
as static inputs. Run the signer from entry to the initial scan at
0x1238 inside the oracle computation. Restrict startup to non-message
queries with no classified row. A caller can reuse its resulting state
for all four stages on a fixed table.

In the logical stage interface, each stage binds the same startup
computation before its former guarded segment. The startup has no
place, nonce or incoming target parameter. For a fixed hash each such
bind returns the same template, preserving the six flag and carry
equations. Its calls satisfy every address restriction, so adding these
binds preserves both the tags and the row predicate.

On the public default input the startup run reaches 0x1238 after
395,521 queries. These include one seed, 447 PRF calls, 380,276
chain calls and 14,797 other unclassified calls. None has tag word
3 or any row. This is a fixture check only.

This construction compares evaluated results. The logical ordered
trace contains another startup prefix for each reached stage. It must
not be used as an equality of raw traces or a price for the submitted
signer. An exact trace consumer would need a separately accounted
setup or a template cached in its state. To connect to the image one
still needs the startup packet condition and equality of the returned
state to the actual setup state on the applicable tables.

## Paid branch

After writing the current answer on the overlay, a selection by
`selectPhys` makes the visit decision the lift of the four-stage
outcome. It charges `chargePhys`. A first failure prepends the place
and stage to the logical history, updates the tape and requires
`Live'` at the decreased counters. This includes the failure log.
An issue has no continuing state.

Use `Live'.to_ht2` for the paid decoder and HT3 walk. The remaining
physical obligations are the available heap and table, the fee, and
the segment starting at the resulting HT2 state. Together with the
startup piece, records and unit skip fee, these give the existing
log-signer cost bound. They do not equate logical calls with physical
charges, or by themselves certify output equivalence.

## Locked startup and the four row regions

Take a finite ambient table D containing every possible machine
request. Such a finite enlargement exists because the byte count
in x11 has only 64 bits and each allowed payload length has a
finite set of byte strings. This is a symbolic domain only.

On this table let C contain every unclassified non-message request.
Use the preimages of the four addresses for R. The startup is
restricted to common requests, so it lies inside C on every tape.
Each restricted segment asks only C and its own row on every input
carry. To see membership in D, follow the ordinary run on the table
with forbidden answers replaced by zero. The restriction omits
requests from this run and creates none. This gives replay locality,
even on the painted tapes. The separate startup agreement obligation
is about the unmodified signer on the actual table.

## Agreement on reached segments

On a fixed table first check the startup trace against the common
predicate. Its guarded state is then precisely the unguarded state.
For each segment reached by the unguarded program check its emitted
requests against the stage permission. This suffices for equal
evaluation, including the returned block count. The logical trace of
the stage is the startup trace followed by the unguarded segment trace.
In particular the returned block count does not charge startup again.

Substitute the equal stage results in execution order. A failing flag
closes that branch. The owner premise occurs only after all three
successes and only at the selected salt, digest, place and incoming
target. A caller can restrict the comparison to selected inputs.

## Reproducible checks

Run from the repository root with a C++17 compiler. Both checks build
temporary copies of the public runner. The images come from the
submitted Lean literals. No other repository is required.

```
python3 -I -B docs/reduction/scripts/SignLogRefusalFixture2752.py
python3 -I -B docs/reduction/scripts/SignLogTargetFixture2752.py
```

The first check changes only HASH replies on the public input. It
uses the two consecutive salts of this fixture and fixed judge
answers keyed by the first two words of the query. It checks the
fourteenth refusal and the subsequent successful HT2 search. A
control skips nonce zero by returning an invalid digest and reaches
the same second nonce. Both runs stop at HT1 entry.

The second check compares the ordered query bytes of the live run
with the representative and the selected replay. It forces three
tree misses by setting the return register to zero and forces the
owner retry by redirecting the successful halt to the owner log
entry. The fifth visit issues. For each of the four retries it checks
the log length and all stored keys, including the even branch key
and odd owner key. The 14 segment comparisons cover 11,463,641 live
requests. These comparisons test only the specified inputs and
include extra executions, so their total cost is not a signer price.

## One table for live comparisons

The overlay first hides the message family and then writes its known
answers. Outside that family it agrees with the original table.
Consequently the base salt is unchanged. The guarded launch and all
four stages avoid the entire message family. Structural induction gives
identical values and ordered calls for each such guarded computation
under the overlay and the original table. The paid decision can
therefore use the original hash directly after digest selection.
The startup and reached-segment premises for the resulting comparison
need to hold only on this original table.
