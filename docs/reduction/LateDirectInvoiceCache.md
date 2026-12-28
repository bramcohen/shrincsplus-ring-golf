# Separating invoice checks from late continuation checks

## Approach

Use the [middle-degree calculation](LateDirectMiddle.md). For each
load and each terminal block, check the four-date invoice sums once.
Store their rounded values and use the table for the continuation
checks. Do this separately for the detailed and pooled prices. The
minimum operation in the page recurrence still chooses between
complete sums.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_invoice_cache.py`.
The [script](scripts/late_direct_invoice_cache.py) replays all 66
openings, with minimum margin 1,191 ppm at load 20. High direct
costs 671,983,643 ticks. Adding 16,334,585 low direct, 89,609,654
projected and 384,789,314 incomplete gives 1,162,717,196. This
leaves 36,853,748 ticks.

The 114,222 detailed and 19,014 pooled entries occupy 141,438
slots including gaps. For the detailed entries use the shared
page rank on the corresponding age-three state. Give each such
rank an ordinal starting at one, ordered by the first load where
it occurs and then by rank. Store the ordinal in a 12-bit field.
For the pool at (i,k,r) the index is (k+r)(k+r+1)+2k+i.
The invoice estimate including the 6,283 ordinal fields is
690,680 hex digits. The script verifies the lookup of every
requested code. Verification in Lean still needs to handle
missing keys explicitly.

## Math for the proof

For an invoice v let x = ceil(v/unit), using the ordinary
load-dependent unit. For x = 0 use zero. Otherwise round x upward
to 12 significant bits as in the [rate cache](LateDirectRateCache.md),
checking each code is below 2¹⁹. If y is the decoded value then
v ≤ x·unit ≤ y·unit. Apply the two inequalities separately to
the detailed and pooled alternatives. Since the eligibility
test is unchanged, their minimum bounds the required invoice.
A missing lookup must fail the check or use a separately proved
fallback. A zero code by itself need not certify a zero invoice.

At a missing page the reconstruction uses the same checked
invoice for the lifted shape, so the [tag comparison](LateDirectTags.md)
is applied before looking up a value. No monotonicity of stored
rounded entries is assumed.

## Size with the reduced banks

| Component | Estimated hex digits |
|---|---:|
| Page headers, entries and state directory | 1,960,823 |
| Detailed and pooled invoices with ordinal map | 690,680 |
| Rounded terminal levels | 130,876 |
| Rate payload at 21 bits per code | 860,071 |
| All 55,172 original rate headers at 28 bits | 386,204 |
| Total | 4,028,654 |

This counts 10,555 fine and 153,268 pooled codes. The estimate
requires regenerating the bank with the shorter detail ranges
and fourth-date reuse. It excludes Lean source, alignment and
proof terms. The existing full banks remain unchanged.
