# Heavy proof alternatives for the cost review

Keep the submission, events and final threshold fixed. The comparisons
below change only the certificate for an upper bound. No Lean throughput
has been measured for the new schedules. All script commands use
python3 -I -B from the repository root. Times in seconds include two
passes in the 19000/s scenario of HeavySchedule2752. A zero saving
in a column means I claim no reduction there.

## Accounting first

The ledger uses the split supplier and leaves unused room in the first
and middle entries. With the split retained use 388974387 and
9256927 + 21242 = 9278169 ticks by RetainedRows2752 §3. Relative to
390492639 and 9286386 this frees 1526469 ticks (1.45575428 µG).
The old **unsplit** middle cap 9286386 is for the retained part alone.
When deleting the split, add 21242 to that cap before invoking
large_rows with keepAll. Relative to the tighter split bill, deleting
the split spends 1547711 ticks. Relative to the current ledger
it spends 21242 ticks. The earlier 711.717264 ledger estimate is valid
with the split, or with separately supplied unrestricted old budgets.

I recommend keeping the split, deleting endpoint 20 in the special
cell and using 287 sweep brackets. Under the same physical hypotheses
this prices the total at most

    109 × 4002 / 4379 + (5335126 + 388974387 + 9278169 + 3 + 236771465) / 1048576
    = 710.30996867047… µG.

Use the sweep sum directly, not the individual old width caps. Keep
the 3 extra ticks in the low-load sum. Apply below_mono and below_add
with the spill as in Uniform2752LargeDirect. The four estimates then
enter large_rows independently. The H3 endpoint proof still rounds
only once per extended interval.

## 3.1.3 and 3.1.4 — fewer sweep brackets

Use [heavy_sweep_roi.py](scripts/heavy_sweep_roi.py). For each width
and load keep a subsequence of 1,2,3,5,8,13,20,29 ending at 29.
For consecutive p,e use precisely the same tariff e in the upper
calculation at e and lower at p. The first lower value is zero.
The nested exit classes partition the event. The previous proof for
an individual class only uses the upper endpoint to dominate every
admissible history, so it also holds for this larger interval. The
permanent last two blocks and the initial width-16 correction remain.
Round the weighted total including sweep spill upward once per row.

For fixed e and length minimize the sum over earlier endpoints p by
appending this last bracket to the best preceding schedule. This is
valid before the ceiling by monotonicity. A second finite minimization
adds the rounded costs of successive rows at fixed total length N.
Only the exhibited schedules need checking in Lean. There are 78
one-byte masks in width/load order. Each bit indexes the original
increasing endpoint list. A common interpreter avoids generating a
theorem per schedule. Reserve about 4 KiB extra for the change.
The row transcript SHA-256 is
`8a9aac0624520c3779180530d675cb70879845cc5f7a664b12cc1328ce3b93c3`.

| N | Ticks | Added µG rounded up | Seconds saved |
|---:|---:|---:|---:|
|624|5284316|0|0|
|565|5284316|0|123|
|435|5285354|0.000990|394|
|345|5294647|0.009853|582|
|287|5335126|0.048457|703|
|265|5386398|0.097353|748|
|221|5801368|0.493100|840|
|194|7157859|1.786750|896|

These alternatives are exclusive. The time model counts
(2N−78) × 11 × 900 scalar entries per pass. Another zero-cost
optimization uses the common two-block suffix once per bracket
when identical. For directed roundings retain **both** lower and
upper vectors. Only reuse equal direction and tariff together.
Without demonstrated repeats credit zero further savings.

## 3.2 and 3.3 — special cell

[heavy_front_roi.py](scripts/heavy_front_roi.py) replays width 32,
load 29, with up to three predecessor choices per endpoint. It
uses the same 36 dates, both supported flag branches and guard
increments as low_row in Uniform2754WorkerThreeRetainedH12752.
The crossed flag in forward.advance records an exit above p in
the first nine blocks while enforcing e. The recurrence expands
the ordinary term plus exactly one modification. All operations
are nonnegative with upward rounding. Unchanged bracket bounds
therefore still apply. For a conservative replacement one may
retain the **whole** old estimate and add the entire new bracket,
without subtracting any rounded old terms. This is valid even when
the old estimate was obtained by a different contraction. In the
actual certificate check the sum of the unchanged terms directly
against the old cap, padding removed terms by zero. This avoids
requiring proofs of the discarded rates. For the
new term use the forward check or compare the alternative directed
implementation against the same allowance before switching.

SHA-256 over the 24 directed records is
`894dd3307df740a887735850d7317a4f47345c5398d5a200eaa646bbdbaef8a5`.
The two price columns below are millionths of a tick rounded up.

| Delete | Replacement | Early | Middle | New whole ticks charged | Main and Extra rates removed | Source B saved | Seconds saved |
|---|---|---:|---:|---:|---|---:|---:|
|20|(13,33]|1603694|1821|3|50,52,53|268230|1170|
|13|(8,20]|36478639839|208394192|36688|43,45,46|265119|1170|
|4|(3,5]|4852425043878|106434115836|1547711 relative to split|none|0|60|

The first two options are exclusive. Removing both requires (8,33],
whose early quote alone exceeds ten million ticks. Dropping 8 alone
would need (5,13] with over three million early ticks before credit
for the removed brackets. Dropping 5 would need (4,8] with over
2.77 million early ticks. For the first three deletions 1,2,3 the
replacement early quotes exceed 40, 45 and 16 million respectively.
I give these no savings in the proposed portfolio. They are poor
choices on these allowances. Terminal 33 is required for coverage.

Rate sets are computed for all nontriple dates, even when the front
is zero. Triple cases have the separate closed form. Removing 20
or 13 eliminates three unique rates in this cell. Byte estimates are
the six corresponding MainR and ExtraR blobs at 3ebc95883. Keep the
fixed Gaps and menu work. Rewire the membership and aggregation
proofs for the retained rates. If other consumers still require a
removed rate, debit its savings. Times use 2 × 3 × (125 + 70).
Removing 4 eliminates no unique rate and 60 seconds estimates only
one ninth of twice the 271-second selection and transport proxy.
This option uses the original caps, as explained above. It cannot
justify removing the entire front certificate.

## Exact storage options

* At 3.2.3.2.5 apply HeavySelectionStorage2752. Ordered term lists
  save 1985485 bytes directly or 2024184 with the dictionary, with
  no additional µG. No speedup credited. Regeneration can cost time.
* At 3.2.3.2 split each 9360-bit donor word into 36 fields of 260
  bits. Use one dictionary for all endpoints. For the 612 literals
  in Uniform2752RetainedDonor at 2c1b0c3c0 I counted 9582 distinct
  fields. The data require (9582 × 260 + 612 × 36 × 14)/4 = 699942
  hex digits. Allow 32768 bytes for code and padding. This saves
  713310 bytes from 1446020. Check the high remainder is zero.
  Decode the field indexed by s, then extract digit i at 26i for
  i < 10. Euclidean division gives the old read. For unrestricted
  indices first divide 10s+i by ten, using zero outside the table.
  Store dictionary chunks for bounded shifts. Zero µG and no time
  credit. This and the selection representation address distinct
  files. Avoid double counting if dropping entire cases.
* The 5.24 MB ArithmeticData module is a separate concern. Simple
  literal deduplication saves only about 4700 digits before decoder
  overhead. Regeneration and sharing matrix coefficients would need
  timing before assigning savings. The physical coverage and rank
  arguments at 3.3.1–4 still apply and get no independent discount.

## 3.4 — date and load options

Run [heavy_projected.py](scripts/heavy_projected.py) normally and
with `--raise-two`. The latter increases each cut by two. Its
transcript SHA-256 is
`7a6c2716437f428c3795b6578676d8e339dd89523151f785b5a3bb2fe92e2328`.
The all-raised result 247099202 is over budget at the ledger prices.
Use only selected substitutions. Each endpoint is an independent
upper bound including discard loss, with the same cut on all eight
dates. Relative to the ledger, raising cuts only at (16,33), (32,36),
(64,37) and (16,45) spends 742482 ticks or 0.708087 µG rounded up
and saves 458418 runs, about 48 seconds. Also raising (16,30)
instead gives total extra 1320238 ticks or 1.259078 µG and saves
640121 runs, about 67 seconds. Same source sizes. These substitutions
have poor returns compared with sweep changes. Keep the existing
nine-load projection and combined actions unless the timing pilot
changes this comparison. The exact mixed-leaf fallback of
HeavySchedule2752 saves 62 seconds and 1024 bytes versus aligned
fours only. It does not save time over nine leaves.

The 3.5 sum and 3.6 checks require no new security allowance.
None of these estimates demonstrates a full verifier fit.
