# Short names in residual declarations

Trade N spends 0 μG and credits 0 s. Target 40000 B less
submission source with high integration risk. Apply only to
internal declarations in a generated submission copy. Keep
the development names and maintain a reversible map for review.
Keep all required axiom reports, including the references to
renamed theorems. Do not change public interfaces, externally
specified names or standard library declarations.

Use the S sizes.tsv digest from ReaderOpen2752. From the
repository root run
`python3 -I -B docs/reduction/scripts/ReaderNames2752.py sizes.tsv --rows`.
The script uses same-size sources at cae8a714ff and the residual
filter in excluded, covering the major structural proposals,
readers, signers and LC. The 2547 surviving files yield 7045
candidate final name components of at least eight ASCII bytes.
The head scan looks for a single occurrence as a declaration in
the wider sample. A five-byte replacement retains the first two
characters, then Z and two base-36 positions. Candidates avoid
the sample's existing tokens. Output SHA256 with LF is
`ae7d33a1718d828a68367a7c3adab20dcf0fc9a02b827b24e0dff0b1eaf36653`.

|Source|B before rejection|
|---|---:|
|Declaration name only|41932|
|Same-file axiom report, at most one per name|14665|
|Other lexical matches, uncapped|163857|
|Other lexical matches, at most two per name|54672|

The last two rows are alternatives. Use **neither** in the
budget. Even a single local declaration named add_assoc does
not identify references to add_assoc elsewhere. Count only
the first two rows and hold 16597 B for rejected names. This
allows separate binder shortening without double counting.
No namespace, open, spacing, option or comment credit.

This script prints a candidate allocation, never a substitution
rule. Select the actual fully qualified declaration and its
resolved references, including references by field notation,
attributes, generated equations and named arguments where
applicable. Reject uncertain cases, conflicts with generated
names and any change to binder resolution. Compare statements
and axiom reports under inverse renaming in the submission
validation. The source budget for N could pay for the extra
12000 B for RS, 16000 B for PW and 12000 B of Fuse if those
proof allowances are all needed. It does not cover all three
at their maximum standalone estimates.
