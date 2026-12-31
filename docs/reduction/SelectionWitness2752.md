# Checked selection table materialization

Apply W23.ST from ResidualMix2752 at
2ca6c797ac21368ff08d9215f36d1213d632f0b6. Historical reference
bramcohen/opus-e1-selection at e9265d769a2d8e403864204539ab85bf2c54eaa2.
The module prefix is Uniform2752RetainedSelectionTab and the
coverage suffixes are 206,207,208,209,211,214,217,220,224,225,227.
Main 7eb47ddebe0ef098ff0499388ae765d7e6012c25 lacks their common
Uniform2752RetainedSelectionCheck supplier. Use a queue integration
with that supplier present.

## Exact interface

In the original Recorded.SelCheck namespace with TK open, the pilot
uses the following declarations. Keep the two theorem statements
and proofs verbatim for every suffix.

~~~lean
def computeTab224 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 224)

def tab224 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab224

theorem small224 : small (Uniform2752InteriorBandTariff.polynomial TK 29 224) = true := by decide +kernel

theorem table224 : table (Uniform2752InteriorBandTariff.polynomial TK 29 224) = tab224 := by decide +kernel
~~~

For each coverage c let T be the original polynomial and v the
candidate literal. The result type contains only naturals, products
and lists. Its equality test is decidable component by component.
The old table theorem checks table T = v directly in the kernel.
By unfolding computeTab this is exactly computeTab = v. No second
equality or assumption about the evaluator is needed. List equality
forces the same length and equality at every position by constructor
injectivity, recursively for the inner entries. Thus reordering,
dropping a duplicate or changing a coefficient to a different
value cannot pass when it changes the list. Keep the small check
separately since equality itself gives no bound on term size.
Clients still use tab and the same equality orientation. The
specification does not depend on the old literal surviving in the
submission.

## Reference comparison

At the historical reference, running
`python3 -I -B docs/reduction/scripts/RetainedSelectionTables2752.py`
reported 11 tables matching 11 source files. Their raw source
total is 2119663 bytes. This is distinct from the 1546839-byte
budget category in ResidualMix2752. Each table enumerates eight
natural counts of total at most four. Appending the slack yields
nine counts summing to four, giving 12 choose 4 = 495 keys.
In the historical literals these occur in lexicographic order.
The inner list entry totals by suffix are as follows.

| Suffixes | Entries per table |
|---|---:|
| 206,207,208 | 3862 |
| 209,211,214 | 3906 |
| 217,220 | 3950 |
| 224,225,227 | 4262 |

Pilot 224 first. Verify the supplier, the two kernel checks and
both axiom reports per module, followed by RetainedSelectionTabs
and its consumers. No elapsed time or integrated byte saving is
claimed before the queue validates the materialization.

## Pilot regeneration

Generator cc84d24e06c6cd9a7aa18ec7540f12174741e158.
Run `python3 -I -B docs/reduction/scripts/SelectionWitness2752.py --pilot --check`.
Use --write in place of --check to regenerate the Lean file.
Tab224 SHA256 is 77db8ed41ebfe111d75d5761f046bc6f1a3cd0e7fbdf90b4c24f9ad05d82486d.
It has 788 raw bytes versus 204454 in the historical source.

## Full regeneration

Omit --pilot in the command above to regenerate or check all eleven.
The generator verifies lexicographic keys, counts and the exact
source line of every theorem with its original proof. leanscan
reported zero on all eleven sources. These raw size differences
exclude Lake registrations and any supplier changes.

~~~
4e19f9a3be9bdf6f26544768245cf9ebb608d327773d9147d6ef85d1282afcf7 src/Uniform2752RetainedSelectionTab206.lean
6f3db6dfe683b8d4daef5d5322792962e6b1c3f6617349ca28c79da468ac3392 src/Uniform2752RetainedSelectionTab207.lean
f972acca7038c71d27908c8604473b182565e4c7bbcd65109e20b41c7764c158 src/Uniform2752RetainedSelectionTab208.lean
342c451b54ae0555d8b3f669e4401bf75c211af2493ec7ab9e1c4765bf16b534 src/Uniform2752RetainedSelectionTab209.lean
efa2079f06a4fee560093162ec6496dd7ebb1b37df69a975c6b180750ed43109 src/Uniform2752RetainedSelectionTab211.lean
ded0d12531b34dcef3999ccee0f27868eefb6beb3f45c996e485ad2b6f99571f src/Uniform2752RetainedSelectionTab214.lean
5a344cc15b049d92bb3239f4587ebbb290b4727dff8fdd0696137f8e6fc24839 src/Uniform2752RetainedSelectionTab217.lean
87584e20c6f950fcedbfdc045b1d69385e5e8fdeee7a93ad89a407f7a9161b44 src/Uniform2752RetainedSelectionTab220.lean
77db8ed41ebfe111d75d5761f046bc6f1a3cd0e7fbdf90b4c24f9ad05d82486d src/Uniform2752RetainedSelectionTab224.lean
47245102efb740e8eaccab7935f85aa7b3fae077109b5d9cdb7decec5abb5869 src/Uniform2752RetainedSelectionTab225.lean
45954039c98c23371c1cb3eea59733272f5445595a58067cbe3dddfd3ba803e3 src/Uniform2752RetainedSelectionTab227.lean
raw bytes 2119663 8668 difference 2110995
~~~

## Queue targets

At 1db8df4020e9b207311d6fc01815ee3fba89a5de the branch supplies
the missing 120 historical source modules at their exact blobs,
including Uniform2752RetainedSelectionCheck
85fa49fa37c5486a86cd69a6e38b061e7fd671b7. The pilot target is
Uniform2752RetainedSelectionTab224. The source inventory also
encounters 47 standard excluded modules provided by the queue.

For the integrated trial use Uniform2752RetainedSelectionProbe
on the follow-up commit. This imports the original eleven
consumer files unchanged, namely Tabs, Rows for nine endpoints,
and All. Require the 22 table probes, the thirteen consumer
reports, and actual success of all nine rowsOk checks. No
rechecking of the historical literal generators is needed in
a submission. Source scans alone do not verify the checks.
