# Meter the first selected place after initial digest misses

Fix a key, message, hash, and its returned top pair. Suppose that the
actual digest picks at indices below (i < 2^{25}) are all none,
and that the pick at (i) is (p). Use the original hash throughout.

Start at the banked startup scan with empty failure history and payment
count zero. At an earlier index (k<i), the digest miss also makes
`selectPhys` miss, regardless of the address exclusion test. The banked
dispatch theorem follows the skip branch. Its closed alternative is
impossible because (k+1 le i < 2^{25}) keeps the scan active at
payment count zero. Thus induction gives the exact banked scan at (i),
still with empty history and zero paid retries, together with an
`Arrived` path.

For each dispatch, the ordinary preparation has 12 instructions,
the checked hash has one instruction, and the ordinary post-hash
dispatch has at most 413 instructions by its cycle bound. Convert
each ordinary instruction and the hash to a prefix with constant
false stop, and concatenate the segments. The prefix from startup
to the scan at (i) costs at most (426i). At index (i) the empty
history does not exclude (p), so the paid dispatch lands at the
actual paid caller for (p) and costs at most 426 further steps.
This gives a prefix from startup to the paid caller of at most
(426(i+1)) steps, with the banked inputs and arrival retained.

The uniform deduction from signing fuel through this paid caller is

    4416150000 + 426 * 2^25 = 18710338032.

Adding the existing launch, upper handoffs, owner suffix and halt
cost gives 21503345138, still below (2^{36}). Thus the signing
output proof extends from index zero to the first selected index
without changing the hash or inventing a prior paid history. A
prefix with earlier selected and failed paid visits needs their
actual return certificates and is a separate argument.
