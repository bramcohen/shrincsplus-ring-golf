# Two-byte copies in the shared stream reader

Use tags 0 through 31 for literals of length tag + 1, and 128 through
255 for the existing three-byte copies of length tag − 125. For a
distance d from 1 to 1024 and length k from 2 to 25 write tag
32 + 4(k−2) + (d−1) div 256 followed by (d−1) mod 256.
Quotient and remainder give this interface in Alias29.Streams.

```lean
theorem short_fields (k d : Nat) (a : 2 ≤ k) (b : k ≤ 25)
    (c : 1 ≤ d) (e : d ≤ 1024) :
    let t := 32 + 4 * (k-2) + (d-1) / 256
    32 ≤ t ∧ t < 128 ∧ (t-32) / 4 + 2 = k ∧
      256 * (t % 4) + (d-1) % 256 + 1 = d
private def inflate (src : ByteArray) (limit : Nat) : ByteArray
```

Since the high digit of d−1 is below four, the tag lies from 32 to
127. Subtracting 32 and dividing by four gives k−2. Its remainder
modulo four is the high digit, so combining with the second byte
and adding one restores d. Both copy forms use the same incremental
append. At offset j in a match starting at i, the source i+j−d is
below i+j and nonnegative. Thus induction on j recovers the required
byte even for overlapping matches.

## Why the longest copy of each kind suffices

Fix a target of length less than 65536. Let C(i) be the minimum
remaining byte count when exactly the first i bytes have been supplied.
Then C(i+1) ≤ C(i). Delete the first byte of the first token of an
optimal parse at i. Shorten a literal or remove it if empty. Shorten
a copy at unchanged distance if still permitted. For a minimal
short copy of length two replace the remaining one byte by a literal
costing two. For a minimal long copy of length three replace the
remaining two bytes by a literal costing three. These operations
are possible because the original first byte is now supplied in
the prefix. Each produces the same prefix at the next token.

Thus for each fixed copy price a longest match minimizes that price
plus the remaining cost. For long copies the two active neighbors
of the current suffix in lexicographic order truncated to 130 bytes
suffice, since prefixes form intervals. Remove suffixes from right
to left so all other active starts are earlier. For short copies
scan the preceding occurrences of the same two bytes within 1024.
After a match of length r, a candidate unequal at offset r cannot
improve it. Check all literal lengths through 32. Reverse induction
now gives optimal byte cost among these tokens. Base85 output length
is monotone in byte count. This does not compare other grammars.

Run docs/reduction/scripts/ShortCopy2752.py. A forward exhaustive
parser agrees on 4095 binary inputs through length 11 and five
boundary cases including distances 1024 and 1025. All 42 prior
streams at d94caa134 round-trip. Payload cost falls from 55552 to
51057 B. Charge the extra reader and proof before taking credit.
